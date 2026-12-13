defmodule Burnish.Positions do
  @moduledoc """
  Where the formatter may rewrite: the positions of the expressions in a
  file that Elixir evaluates as code.

  A macro receives its arguments as code, so a rewrite there changes
  what it sees: `expr(1 + 1)` would see `2`, and `assert x == 4 + 45`
  quotes its expression in its failure message. Without compiling, any
  call may be a macro, so a call's arguments count as evaluated only for
  `Kernel`'s functions by name and arity, forms that run their blocks
  and clauses (`if`, `case`, `fn` and the like), calls to an Erlang
  module or to a macro-free standard module whose name the file does not
  alias, and local calls to a function the file's one module defines
  (`evaluates_arguments?/3`, `aliased/1`, `locals/1`). Patterns,
  function heads and quoted code are never positions.

  A position is a path from the root: each step indexes a tuple, and a
  list cell counts as a pair of head (0) and tail (1), so no step needs
  arithmetic. `test/laws/positions_test.exs` proves that every position
  `positions/2` gives is evaluated, by a table the law states of which
  parts of each form Elixir evaluates, and that `put/3` puts its code
  where `at/2` then finds it and leaves every other position as it was.

  Written as plain clauses and recursion, without `Enum`, so that Lynx
  translates it.
  """

  @defs [:def, :defp, :defmacro, :defmacrop]

  # The Kernel macros and special forms listed run the code in their
  # arguments, blocks and clauses. `defimpl`'s body is a module body, and
  # `<>` evaluates both operands outside a pattern, where no position is.
  # Each is known by name and arity: `put_in/3` is a function, but
  # `put_in/2` reads its first argument as a path, and an import may
  # bring in a macro with a function's name at another arity.
  @evaluating Kernel.__info__(:functions) ++
                [if: 2, unless: 2, case: 2, cond: 1, try: 1, receive: 1, defmodule: 2] ++
                [defimpl: 2, defimpl: 3, <>: 2] ++
                [|>: 2, &&: 2, ||: 2, !: 1, and: 2, or: 2]

  # By name: no local function shadows a special form at any arity
  # (`Kernel.SpecialForms` declares `import/2`, and `import(x)` is the
  # special form too).
  @special_forms for {name, _arity} <- Kernel.SpecialForms.__info__(:macros), uniq: true, do: name

  # Special forms that take any number of arguments.
  @variadic [:with, :for, :fn, :__block__, :{}, :%{}]

  # A call to one of these is a function call unless the file aliases
  # its name to another module.
  @plain_modules (for name <- ~w(Enum Map List String Keyword MapSet Tuple Float Access Path
                                 File IO Process Atom Function Base URI Stream Range Date Time
                                 DateTime NaiveDateTime System Registry Node Port)a,
                      module = Module.concat([name]),
                      Code.ensure_loaded?(module),
                      module.__info__(:macros) == [] do
                    name
                  end)

  # Modules `Burnish.Core` names boolean calls of, `Integer` among them
  # though it has macros: a file that aliases one of these names means
  # another module by it.
  @boolean_modules for {module, _name, _arity} <- elem(Burnish.Core.boolean_calls(), 1),
                       uniq: true,
                       do: module

  # An aliased name means another module, whose function may have no
  # shorter arity.
  @default_modules for {module, _name, _arity, _index, _default} <- Burnish.Defaults.defaults(),
                       uniq: true,
                       do: module

  @fusion_modules Burnish.Fusion.modules()

  @typedoc "A path from the root: at each step, a tuple's element, or a list cell's head (0) or tail (1)."
  @type position() :: [non_neg_integer()]

  @typedoc "A standard module's name the file aliases, or a function its module defines."
  @type name() :: atom() | {atom(), arity()}

  @doc """
  The positions of the expressions in `ast` the formatter may rewrite,
  each before those within it. `aliased` lists the standard modules'
  names the file aliases to other modules (`aliased/1`), whose calls may
  then be macros, and the functions the file's module defines
  (`locals/1`), whose calls are not.
  """
  @spec positions(Macro.t(), [name()]) :: [position()]
  def positions({form, _meta, args}, aliased) when is_list(args),
    do: call(class(form), form, args, aliased)

  def positions({a, b}, aliased),
    do: concat(under(0, positions(a, aliased)), under(1, positions(b, aliased)))

  def positions([head | tail], aliased),
    do: concat(under(0, positions(head, aliased)), under(1, positions(tail, aliased)))

  def positions(_leaf, _aliased), do: []

  # A function's body, not its head; the right of a clause, a match or a
  # generator, not its pattern.
  defp call(:binder, _form, [_left, right], aliased),
    do: under(2, under(1, under(0, positions(right, aliased))))

  defp call(:quote, _form, _args, _aliased), do: []

  # A pipe's right is not an expression of its own, as the pipe adds an
  # argument to it; only its arguments may be. Its left is the call's
  # first argument, so a macro there receives it as code (`x |> dbg()`)
  # and it is a position only where the call's arguments are.
  defp call(:pipe, _form, [left, {form, _meta, args}], aliased) when is_list(args) do
    case evaluates_arguments?(form, [left | args], aliased) do
      true ->
        [
          []
          | under(
              2,
              concat(
                under(0, positions(left, aliased)),
                under(1, under(0, under(2, positions(args, aliased))))
              )
            )
        ]

      false ->
        [[]]
    end
  end

  defp call(:pipe, _form, [_left, _right], _aliased), do: [[]]

  defp call(:call, form, args, aliased) do
    case evaluates_arguments?(form, args, aliased) do
      true -> [[] | under(2, positions(args, aliased))]
      false -> [[]]
    end
  end

  defp call(_class, _form, _args, _aliased), do: [[]]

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

  @doc """
  Whether a call to `form` with `args` evaluates its arguments as code.
  `names` holds the standard modules' names the file aliases to other
  modules and, as `{name, arity}`, the functions its module defines
  (`locals/1`), whose local calls are function calls.
  """
  @spec evaluates_arguments?(Macro.t(), [Macro.t()], [name()]) :: boolean()
  def evaluates_arguments?(form, args, names) when is_atom(form),
    do: form in @variadic or known?({form, arity(args)}, names)

  # Elixir writes `Kernel.to_string/1`, a macro, with an atom receiver
  # for interpolation; any other atom is an Erlang module, or `Access`,
  # which `x[key]` calls, unless the file writes an Elixir module as an
  # atom (`Burnish.Formatter` leaves such a file alone).
  def evaluates_arguments?({:., _meta, [Kernel, _fun]}, _args, _aliased), do: false

  def evaluates_arguments?({:., _meta, [module, _fun]}, _args, _aliased) when is_atom(module),
    do: true

  def evaluates_arguments?(
        {:., _meta, [{:__aliases__, _alias_meta, [module]}, _fun]},
        _args,
        aliased
      ),
      do: module in @plain_modules and not listed?(module, aliased)

  def evaluates_arguments?(_form, _args, _aliased), do: false

  defp known?(function, names), do: listed?(function, names) or function in @evaluating

  defp arity([_arg | args]), do: arity(args) + 1
  defp arity(_args), do: 0

  defp listed?(name, [listed | names]), do: name === listed or listed?(name, names)
  defp listed?(_name, _names), do: false

  @doc """
  The standard modules' names (`Enum`, `Map`, `Integer`, ...) that `ast`
  aliases to other modules, by `alias`, `alias ..., as:`,
  `require ..., as:`, or a nested `defmodule`, which aliases its first
  segment. Aliases a macro brings in, as `use` may, are not seen.
  Outside the laws: it decides only which names `positions/2` distrusts.
  """
  @spec aliased(Macro.t()) :: [atom()]
  def aliased(ast) do
    {_ast, names} = Macro.prewalk(ast, [], &alias_names/2)

    names
    |> Enum.filter(
      &(&1 in @plain_modules or &1 in @boolean_modules or &1 in @default_modules or
          &1 in @fusion_modules)
    )
    |> Enum.uniq()
  end

  defp alias_names({:defmodule, _meta, [_name, body]} = ast, names) do
    {_body, nested} =
      Macro.prewalk(body, [], fn
        {:defmodule, _meta, [{:__aliases__, _alias_meta, [first | _rest]}, _body]} = inner, acc ->
          {inner, [first | acc]}

        inner, acc ->
          {inner, acc}
      end)

    {ast, nested ++ names}
  end

  defp alias_names({:alias, _meta, [target | opts]} = ast, names),
    do: {ast, (as_name(opts) || last_segments(target)) ++ names}

  defp alias_names({:require, _meta, [_target | opts]} = ast, names),
    do: {ast, (as_name(opts) || []) ++ names}

  defp alias_names(ast, names), do: {ast, names}

  @doc """
  The functions, as `{name, arity}`, that the one module `ast` defines
  declares with `def` or `defp`, with an arity for each default argument
  a head leaves out. A local call to one is a function call, as an
  import of a macro of the same name and arity would not compile.

  None when `ast` defines no module or more than one (a call in one may
  name the other's function and be an import), a protocol or an
  implementation, or holds code outside its module (a script's code may
  import a macro of the same name). Excluded are names the module also declares as a
  macro, names a `quote` declares for another module, and special forms:
  `def import(x)` compiles, but `import(x)` is still the special form.
  Outside the laws, like `aliased/1`: it decides only which local calls
  `positions/2` trusts.
  """
  @spec locals(Macro.t()) :: [{atom(), arity()}]
  def locals(ast) do
    case {alone?(ast), modules(ast, 0)} do
      {true, 1} ->
        {functions, macros} = declared(ast, {[], []})

        functions
        |> Enum.uniq()
        |> Enum.reject(fn {name, _arity} = f -> f in macros or name in @special_forms end)

      _none_or_several ->
        []
    end
  end

  @doc """
  The names of the macros `ast` declares with `defmacro` or `defmacrop`,
  in any module. A macro may read or bind its caller's variables, which
  `Burnish.Formatter` keeps rewrites away from. Outside the laws.
  """
  @spec macros(Macro.t()) :: [atom()]
  def macros(ast) do
    {_functions, macros} = declared(ast, {[], []})
    macros |> Enum.map(&elem(&1, 0)) |> Enum.uniq()
  end

  @modules [:defmodule, :defprotocol, :defimpl]

  # A file of one `defmodule` and nothing else: code outside it, as a
  # script may have, could import a macro of a function's name.
  defp alone?({:defmodule, _meta, _args}), do: true
  defp alone?({:__block__, _meta, [single]}), do: alone?(single)
  defp alone?(_forms), do: false

  defp modules({form, _meta, args}, count) when form in @modules,
    do: modules(args, count + 1)

  defp modules({form, _meta, args}, count), do: modules(args, modules(form, count))
  defp modules({a, b}, count), do: modules(b, modules(a, count))
  defp modules([head | tail], count), do: modules(tail, modules(head, count))
  defp modules(_leaf, count), do: count

  defp declared({:quote, _meta, _args}, acc), do: acc

  defp declared({kind, _meta, [head | _body]}, {functions, macros})
       when kind in [:def, :defp, :defmacro, :defmacrop] do
    arities = arities(head)

    case kind in [:def, :defp] do
      true -> {arities ++ functions, macros}
      false -> {functions, arities ++ macros}
    end
  end

  defp declared({form, _meta, args}, acc), do: declared(args, declared(form, acc))
  defp declared({a, b}, acc), do: declared(b, declared(a, acc))
  defp declared([head | tail], acc), do: declared(tail, declared(head, acc))
  defp declared(_leaf, acc), do: acc

  defp arities({:when, _meta, [head | _guards]}), do: arities(head)

  defp arities({name, _meta, args}) when is_atom(name) and is_list(args) do
    defaults = Enum.count(args, &match?({:\\, _meta, [_arg, _default]}, &1))
    for arity <- (length(args) - defaults)..length(args)//1, do: {name, arity}
  end

  defp arities({name, _meta, context}) when is_atom(name) and is_atom(context), do: [{name, 0}]
  defp arities(_head), do: []

  defp as_name([opts]) when is_list(opts) do
    case Keyword.get(opts, :as) do
      {:__aliases__, _meta, [name]} -> [name]
      _none -> nil
    end
  end

  defp as_name(_opts), do: nil

  defp last_segments({:__aliases__, _meta, segments}), do: [List.last(segments)]

  defp last_segments({{:., _meta, [_base, :{}]}, _call_meta, inner}),
    do: Enum.flat_map(inner, &last_segments/1)

  defp last_segments(_target), do: []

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

  defp under(step, [position | positions]), do: [[step | position] | under(step, positions)]
  defp under(_step, _positions), do: []

  defp concat([position | positions], more), do: [position | concat(positions, more)]
  defp concat(_positions, more), do: more
end
