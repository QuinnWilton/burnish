defmodule Burnish.Lower do
  @moduledoc """
  Moves between Elixir's AST and `Burnish.Core`.

  Only a subtree made entirely of the forms the core models is lowered:
  integer, boolean, `nil` and atom literals, variables, `+`, `-`, `*`,
  `==`, `!`, `&&`, `||` and `if`/`else`. Anything else, a call above
  all, may raise or have effects the core cannot see, so a subtree that
  holds one is not lowered: its lowerable parts are, separately.

  This assumes `Kernel`'s operators and `if`. A module that imports its
  own (`import Kernel, except: [+: 2]`) means something else by them;
  `Burnish.Formatter` leaves such a file alone.
  """

  alias Burnish.Core

  @ops %{:+ => :add, :- => :sub, :* => :mul, :== => :eq}
  @tags Map.new(@ops, fn {k, v} -> {v, k} end)

  @doc "The core expression `ast` stands for, or `:error` if it holds a form the core lacks."
  @spec lower(Macro.t()) :: {:ok, Core.t()} | :error
  def lower({:__block__, _meta, [literal]}) when not is_list(literal), do: literal(literal)

  def lower({name, _meta, context} = _var) when is_atom(name) and is_atom(context) do
    case Atom.to_string(name) do
      "_" <> _ -> :error
      _ -> {:ok, {:var, name}}
    end
  end

  def lower({op, _meta, [a, b]}) when is_map_key(@ops, op) do
    with {:ok, a} <- lower(a), {:ok, b} <- lower(b), do: {:ok, {:op, @ops[op], a, b}}
  end

  def lower({:!, _meta, [a]}) do
    with {:ok, a} <- lower(a), do: {:ok, {:not, a}}
  end

  def lower({:&&, _meta, [a, b]}) do
    with {:ok, a} <- lower(a), {:ok, b} <- lower(b), do: {:ok, {:and, a, b}}
  end

  def lower({:||, _meta, [a, b]}) do
    with {:ok, a} <- lower(a), {:ok, b} <- lower(b), do: {:ok, {:or, a, b}}
  end

  def lower({:if, _meta, [c, clauses]}) when is_list(clauses) do
    with {:ok, branches} <- branches(clauses),
         {:ok, c} <- lower(c),
         {:ok, t} <- lower(Keyword.get(branches, :do)),
         {:ok, e} <- lower(Keyword.get(branches, :else, nil)) do
      {:ok, {:if, c, t, e}}
    end
  end

  def lower(literal), do: literal(literal)

  defp literal(value) when is_integer(value) or is_atom(value), do: {:ok, {:lit, value}}
  defp literal(_value), do: :error

  # `do`/`else` branches, with the formatter's wrapped keys unwrapped.
  defp branches(clauses) do
    pairs = Enum.map(clauses, fn {key, value} -> {unwrap(key), value} end)

    if pairs != [] and Enum.all?(pairs, fn {key, _} -> key in [:do, :else] end) and
         Keyword.has_key?(pairs, :do),
       do: {:ok, pairs},
       else: :error
  end

  defp unwrap({:__block__, _meta, [key]}), do: key
  defp unwrap(key), do: key

  @doc """
  Elixir's AST for `expr`, reusing `original` (the AST it was lowered
  from) wherever `expr` keeps its form: a subtree that lowers to the same
  core is kept as written, and a node of the same form keeps its
  metadata, so a one-line `if` stays one line and a literal keeps its
  token. Only what the rewrite changed is built afresh.
  """
  @spec raise_like(Core.t(), Macro.t()) :: Macro.t()
  def raise_like(expr, original) do
    case lower(original) do
      {:ok, ^expr} -> original
      {:ok, _old} -> rebuild(expr, original)
      :error -> raise_ast(expr, line(original))
    end
  end

  defp rebuild({:op, op, a, b} = expr, {sym, meta, [oa, ob]} = original) do
    if Map.fetch!(@tags, op) == sym,
      do: {sym, meta, [raise_like(a, oa), raise_like(b, ob)]},
      else: raise_ast(expr, line(original))
  end

  defp rebuild({:not, a}, {:!, meta, [oa]}), do: {:!, meta, [raise_like(a, oa)]}

  defp rebuild({:and, a, b}, {:&&, meta, [oa, ob]}),
    do: {:&&, meta, [raise_like(a, oa), raise_like(b, ob)]}

  defp rebuild({:or, a, b}, {:||, meta, [oa, ob]}),
    do: {:||, meta, [raise_like(a, oa), raise_like(b, ob)]}

  defp rebuild({:if, c, t, e} = expr, {:if, meta, [oc, clauses]} = original) do
    {:ok, branches} = branches(clauses)

    if Keyword.has_key?(branches, :else) or e == {:lit, nil} do
      clauses =
        Enum.map(clauses, fn {key, value} ->
          case unwrap(key) do
            :do -> {key, raise_like(t, value)}
            :else -> {key, raise_like(e, value)}
          end
        end)

      {:if, meta, [raise_like(c, oc), clauses]}
    else
      raise_ast(expr, line(original))
    end
  end

  defp rebuild(expr, original), do: raise_ast(expr, line(original))

  defp line({_form, meta, _args}) when is_list(meta), do: Keyword.take(meta, [:line])
  defp line(_ast), do: []

  @doc "Elixir's AST for `expr`, with `meta` on every node it builds."
  @spec raise_ast(Core.t(), keyword()) :: Macro.t()
  # A literal is wrapped as the formatter's own AST wraps one, so it has a
  # line for the comments above it to stay above.
  def raise_ast({:lit, value}, []), do: value

  def raise_ast({:lit, value}, meta) when is_integer(value),
    do: {:__block__, [token: Integer.to_string(value)] ++ meta, [value]}

  def raise_ast({:lit, value}, meta), do: {:__block__, meta, [value]}
  def raise_ast({:var, name}, meta), do: {name, meta, nil}

  def raise_ast({:op, op, a, b}, meta),
    do: {@tags[op], meta, [raise_ast(a, meta), raise_ast(b, meta)]}

  def raise_ast({:not, a}, meta), do: {:!, meta, [raise_ast(a, meta)]}
  def raise_ast({:and, a, b}, meta), do: {:&&, meta, [raise_ast(a, meta), raise_ast(b, meta)]}
  def raise_ast({:or, a, b}, meta), do: {:||, meta, [raise_ast(a, meta), raise_ast(b, meta)]}

  def raise_ast({:if, c, t, e}, meta),
    do: {:if, meta, [raise_ast(c, meta), [do: raise_ast(t, meta), else: raise_ast(e, meta)]]}
end
