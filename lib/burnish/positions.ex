defmodule Burnish.Positions do
  @moduledoc """
  Where the formatter may rewrite: the positions of the expressions in a
  file that Elixir evaluates as code.

  A macro receives its arguments as code, so a rewrite there changes
  what the macro sees: `expr(1 + 1)` would see `2`, and `assert x == 4 +
  45` quotes its expression in its failure message. Without compiling,
  any call may be a macro, so a call's arguments count as evaluated only
  if it is one of `Kernel`'s functions, one of the forms that run the
  code in their blocks and clauses (`if`, `case`, `fn` and the like), or
  a call to an Erlang module or a standard module that defines no
  macros (`evaluates_arguments?/1`). Patterns, function heads and quoted
  code are never evaluated as expressions.

  A position is a path from the root: each step the index of an element
  of a tuple, a list cell counting as a pair of its head (0) and its
  tail (1), so that no step needs arithmetic. `test/laws/positions_test.exs`
  proves that every position `positions/1` gives is evaluated, by a
  table the law states of which parts of each form Elixir evaluates;
  that `put/3` puts its code where `at/2` then finds it; and that it
  leaves every position apart from it as it was.

  Written as plain clauses and recursion, without `Enum`, so that Lynx
  translates it.
  """

  @defs [:def, :defp, :defmacro, :defmacrop]

  # Kernel's functions evaluate their arguments; so do the forms that run
  # the code in their blocks and clauses.
  @evaluating Enum.uniq(
                Keyword.keys(Kernel.__info__(:functions)) ++
                  [:if, :unless, :case, :cond, :with, :for, :fn, :try, :receive, :__block__] ++
                  [:|>, :&&, :||, :!, :and, :or, :not, :{}, :%{}, :defmodule]
              )

  # Standard modules that define no macros: a call to one is a function call.
  @plain_modules ~w(Enum Map List String Keyword MapSet Tuple Float Access Path File IO
                    Process Atom Function Base URI Stream Range Date Time DateTime
                    NaiveDateTime System Registry Node Port)a

  @typedoc "A path from the root: at each step, a tuple's element, or a list cell's head (0) or tail (1)."
  @type position() :: [non_neg_integer()]

  @doc """
  The positions in `ast`, itself evaluated as code, of the expressions the
  formatter may rewrite, each before those within it.
  """
  @spec positions(Macro.t()) :: [position()]
  def positions({form, _meta, args}) when is_list(args), do: call(class(form), form, args)
  def positions({a, b}), do: concat(under(0, positions(a)), under(1, positions(b)))
  def positions([head | tail]), do: concat(under(0, positions(head)), under(1, positions(tail)))
  def positions(_leaf), do: []

  # A function's body, not its head; the right of a clause, a match or a
  # generator, not its pattern.
  defp call(:binder, _form, [_left, right]), do: under(2, under(1, under(0, positions(right))))

  defp call(:quote, _form, _args), do: []

  # A pipe's right is not an expression of its own, as the pipe adds an
  # argument to it: only its arguments are, if it evaluates them.
  defp call(:pipe, _form, [left, {form, _meta, args}]) when is_list(args) do
    call =
      case evaluates_arguments?(form) do
        true -> under(2, positions(args))
        false -> []
      end

    [[] | under(2, concat(under(0, positions(left)), under(1, under(0, call))))]
  end

  defp call(:pipe, _form, [left, _right]), do: [[] | under(2, under(0, positions(left)))]

  defp call(:call, form, args) do
    case evaluates_arguments?(form) do
      true -> [[] | under(2, positions(args))]
      false -> [[]]
    end
  end

  defp call(_class, _form, _args), do: [[]]

  @doc """
  What kind of form a call to `form` is: one that binds the patterns on
  its left (`:binder`), a `quote`, a pipe, or any other call.
  """
  @spec class(Macro.t()) :: :binder | :quote | :pipe | :call
  for form <- @defs ++ [:->, :=, :<-] do
    def class(unquote(form)), do: :binder
  end

  def class(:quote), do: :quote
  def class(:|>), do: :pipe
  def class(_form), do: :call

  @doc "Whether a call to `form` evaluates its arguments as code."
  @spec evaluates_arguments?(Macro.t()) :: boolean()
  def evaluates_arguments?(form) when is_atom(form), do: form in @evaluating
  def evaluates_arguments?({:., _meta, [module, _fun]}) when is_atom(module), do: true

  def evaluates_arguments?({:., _meta, [{:__aliases__, _alias_meta, [module]}, _fun]}),
    do: module in @plain_modules

  def evaluates_arguments?(_form), do: false

  @doc "What is at `position` in `ast`, or `:error` if nothing is."
  @spec at(Macro.t(), position()) :: {:ok, Macro.t()} | :error
  def at(ast, []), do: {:ok, ast}
  def at({a, _b}, [0 | rest]), do: at(a, rest)
  def at({_a, b}, [1 | rest]), do: at(b, rest)
  def at({a, _b, _c}, [0 | rest]), do: at(a, rest)
  def at({_a, b, _c}, [1 | rest]), do: at(b, rest)
  def at({_a, _b, c}, [2 | rest]), do: at(c, rest)
  def at([head | _tail], [0 | rest]), do: at(head, rest)
  def at([_head | tail], [1 | rest]), do: at(tail, rest)
  def at(_ast, _position), do: :error

  @doc "`ast` with what is at `position` replaced by `new`, or `:error` if nothing is."
  @spec put(Macro.t(), position(), Macro.t()) :: {:ok, Macro.t()} | :error
  def put(_ast, [], new), do: {:ok, new}
  def put({a, b}, [0 | rest], new), do: with({:ok, a} <- put(a, rest, new), do: {:ok, {a, b}})
  def put({a, b}, [1 | rest], new), do: with({:ok, b} <- put(b, rest, new), do: {:ok, {a, b}})

  def put({a, b, c}, [0 | rest], new),
    do: with({:ok, a} <- put(a, rest, new), do: {:ok, {a, b, c}})

  def put({a, b, c}, [1 | rest], new),
    do: with({:ok, b} <- put(b, rest, new), do: {:ok, {a, b, c}})

  def put({a, b, c}, [2 | rest], new),
    do: with({:ok, c} <- put(c, rest, new), do: {:ok, {a, b, c}})

  def put([head | tail], [0 | rest], new),
    do: with({:ok, head} <- put(head, rest, new), do: {:ok, [head | tail]})

  def put([head | tail], [1 | rest], new),
    do: with({:ok, tail} <- put(tail, rest, new), do: {:ok, [head | tail]})

  def put(_ast, _position, _new), do: :error

  # Each position with `step` in front.
  defp under(step, [position | positions]), do: [[step | position] | under(step, positions)]
  defp under(_step, _positions), do: []

  defp concat([position | positions], more), do: [position | concat(positions, more)]
  defp concat(_positions, more), do: more
end
