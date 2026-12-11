defmodule Burnish.Formatter do
  @moduledoc """
  A `mix format` plugin that simplifies before it formats.

      # .formatter.exs
      [plugins: [Burnish.Formatter], inputs: ["{lib,test}/**/*.{ex,exs}"]]

  It claims `.ex` and `.exs` files, so it replaces Elixir's formatter for
  them: it parses as `Code.format_string!/2` does, simplifies each
  expression `Burnish.Lower` can lower, and prints the result with the
  file's comments. A file with nothing to simplify comes out exactly as
  Elixir's formatter would print it.

  Only expressions are simplified, never patterns, guards or quoted code,
  and only where they are known to be evaluated. A macro receives its
  arguments as code, so `expr(1 + 1)` and `assert x == 4 + 45` hold data
  a rewrite would change: a macro sees `2` where it saw `1 + 1`, and
  `assert`'s failure message quotes the expression. Without compiling,
  any call may be a macro, so the formatter descends only into
  arguments it knows are evaluated: those of `Kernel`'s functions and of
  the forms that run their bodies (`if`, `case`, `fn` and the like), and
  calls to Erlang modules and to standard modules that define no macros.

  Constant folding is left out: `60 + 60 + 345` says where `465` came
  from, which a formatter should keep.
  """

  @behaviour Mix.Tasks.Format

  alias Burnish.{Lower, Simplify}

  @rules [:add_zero, :mul_zero, :add_comm, :if_same]

  # Kernel's functions evaluate their arguments; so do the forms that run
  # the code in their blocks and clauses.
  @evaluating MapSet.new(
                Keyword.keys(Kernel.__info__(:functions)) ++
                  [:if, :unless, :case, :cond, :with, :for, :fn, :try, :receive, :__block__] ++
                  [:|>, :&&, :||, :!, :and, :or, :not, :{}, :%{}, :defmodule]
              )

  # Standard modules that define no macros: a call to one is a function call.
  @plain_modules ~w(Enum Map List String Keyword MapSet Tuple Float Access Path File IO
                    Process Atom Function Base URI Stream Range Date Time DateTime
                    NaiveDateTime System Registry Node Port)a

  @impl true
  def features(_opts), do: [extensions: [".ex", ".exs"]]

  @impl true
  def format(contents, opts) do
    {line_length, opts} = Keyword.pop(opts, :line_length, 98)

    to_quoted_opts =
      [
        unescape: false,
        literal_encoder: &{:ok, {:__block__, &2, [&1]}},
        token_metadata: true,
        emit_warnings: false
      ] ++ opts

    {forms, comments} = Code.string_to_quoted_with_comments!(contents, to_quoted_opts)

    {forms, changed?} =
      if overrides_kernel?(forms), do: {forms, false}, else: rewrite(forms)

    doc =
      if changed?,
        do: Code.quoted_to_algebra(forms, [comments: comments, escape: false] ++ opts),
        else: Code.Formatter.to_algebra(forms, [comments: comments] ++ opts)

    case doc |> Inspect.Algebra.format(line_length) |> IO.iodata_to_binary() do
      "" -> ""
      formatted -> formatted <> "\n"
    end
  end

  @doc false
  @spec rewrite(Macro.t()) :: {Macro.t(), boolean()}
  def rewrite(forms) do
    {forms, changed} = walk(forms, false)
    {forms, changed}
  end

  # Patterns and quoted code are left as they are; everything else is an
  # expression, simplified where it lowers whole.
  defp walk({def, meta, [head, body]}, changed)
       when def in [:def, :defp, :defmacro, :defmacrop] do
    {body, changed} = walk(body, changed)
    {{def, meta, [head, body]}, changed}
  end

  defp walk({kind, meta, [left, right]}, changed) when kind in [:->, :=, :<-] do
    {right, changed} = walk(right, changed)
    {{kind, meta, [left, right]}, changed}
  end

  defp walk({:quote, _meta, _args} = quoted, changed), do: {quoted, changed}

  defp walk({form, meta, args} = ast, changed) when is_list(args) do
    case simplify(ast) do
      {:ok, new} ->
        {new, true}

      :error ->
        if evaluates_arguments?(form) do
          {args, changed} = walk(args, changed)
          {{form, meta, args}, changed}
        else
          {ast, changed}
        end
    end
  end

  defp walk(list, changed) when is_list(list) do
    Enum.map_reduce(list, changed, &walk/2)
  end

  defp walk({a, b}, changed) do
    {a, changed} = walk(a, changed)
    {b, changed} = walk(b, changed)
    {{a, b}, changed}
  end

  defp walk(other, changed), do: {other, changed}

  defp evaluates_arguments?(form) when is_atom(form), do: MapSet.member?(@evaluating, form)

  defp evaluates_arguments?({:., _meta, [module, _fun]}) when is_atom(module), do: true

  defp evaluates_arguments?({:., _meta, [{:__aliases__, _, [module]}, _fun]}),
    do: module in @plain_modules

  defp evaluates_arguments?(_form), do: false

  defp simplify(ast) do
    with {:ok, core} <- Lower.lower(ast),
         %{term: new, checked?: true} when new != core <- Simplify.simplify(core, rules: @rules) do
      {:ok, Lower.raise_like(new, ast)}
    else
      _ -> :error
    end
  end

  defp overrides_kernel?(forms) do
    {_, found?} =
      Macro.prewalk(forms, false, fn
        {:import, _, [{:__aliases__, _, [:Kernel]}, _opts]} = ast, _found -> {ast, true}
        ast, found -> {ast, found}
      end)

    found?
  end
end
