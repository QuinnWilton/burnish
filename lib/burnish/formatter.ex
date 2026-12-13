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
  arguments it knows are evaluated: those of `Kernel`'s functions, by
  name and arity, and of the forms that run their bodies (`if`, `case`,
  `fn` and the like), and calls to Erlang modules and to standard
  modules that define no macros, unless the file aliases the module's
  name to another (`Burnish.Positions`).

  Constant folding is left out: `60 + 60 + 345` says where `465` came
  from, which a formatter should keep. The rules are chosen with the
  `:burnish` option, from those `Burnish.Check` proves:

      [plugins: [Burnish.Formatter], burnish: [rules: [:add_zero, :if_not]]]

  And the relation a rewrite keeps with the `:relation` option
  (`t:Burnish.Fusion.relation/0`). By default, `:same`, a rewrite keeps
  every value, exception and call. `:raises` also lets a rewrite change
  which exception the code raises, and what it calls before raising,
  never whether it raises or what it returns: it writes `xs |>
  Enum.map(f) |> Enum.join(", ")` as `xs |> Enum.map_join(", ", f)`. It
  suits code no caller tells those exceptions apart in, which a test's
  `assert_raise` does, so a `.formatter.exs` in `lib/` may choose it
  where the one in `test/` does not:

      [plugins: [Burnish.Formatter], burnish: [relation: :raises]]
  """

  @behaviour Mix.Tasks.Format

  alias Burnish.{Fusion, Lower, Positions, Rewrite, Simplify}

  # Off by default: the rules that decide by a literal (`if true`, `false
  # && x`), as a literal condition is often a switch left in on purpose;
  # and those that remove a probable mistake (`x - x`, `x == x`, `a &&
  # a`), as a formatter should not hide what a linter would flag.
  @rules [
    :add_zero,
    :mul_zero,
    :mul_one,
    :sub_zero,
    :add_comm,
    :if_same,
    :if_not,
    :if_negate,
    :not_not,
    :eq_true,
    :eq_false,
    :if_bool,
    :and_true,
    :or_false,
    :if_or,
    :if_and,
    :not_eq,
    :not_ne,
    :not_lt,
    :not_gt,
    :not_le,
    :not_ge,
    :ne_true,
    :ne_false,
    :if_true,
    :if_false,
    :if_not_and,
    :if_not_or,
    :nested_and,
    :nested_or,
    :and_assoc,
    :or_assoc
  ]

  # The operators the core models, whose operands a rewrite may build.
  @operators [:+, :-, :*, :==, :!=, :<, :>, :<=, :>=, :!, :&&, :||]
  @block_operators @operators ++ [:and, :or, :not]

  @impl true
  def features(_opts), do: [extensions: [".ex", ".exs"]]

  @impl true
  def format(contents, opts) do
    {line_length, opts} = Keyword.pop(opts, :line_length, 98)
    {burnish, opts} = Keyword.pop(opts, :burnish, [])
    rules = Keyword.get(burnish, :rules, @rules)
    relation = relation!(Keyword.get(burnish, :relation, :same))

    to_quoted_opts =
      [
        unescape: false,
        literal_encoder: &{:ok, {:__block__, &2, [&1]}},
        token_metadata: true,
        emit_warnings: false
      ] ++ opts

    {forms, comments} = Code.string_to_quoted_with_comments!(contents, to_quoted_opts)

    {rewritten, done} =
      if opaque_calls?(forms), do: {forms, []}, else: rewrite(forms, rules, comments, relation)

    original = fn ->
      forms |> Code.Formatter.to_algebra([comments: comments] ++ opts) |> render(line_length)
    end

    with [_ | _] <- done,
         {:ok, printed} <-
           print(rewritten, done, [comments: comments, escape: false] ++ opts, line_length),
         true <- printed_as?(printed, rewritten, to_quoted_opts) do
      printed
    else
      _unchanged -> original.()
    end
  end

  # Elixir's printer raises on a call with a keyword argument whose keys
  # are plain atoms, as `quote` writes them and as `Burnish.Lower` builds
  # an `if`, where a do-block cannot go (the value of a map's key, say).
  # The keys written as the parser writes keyword keys print there, as
  # `do:`, so the printer is tried with them before the file is left as
  # Elixir alone formats it. They print a do-block as `do:` elsewhere
  # too, which is why they are the second try.
  defp print(ast, done, opts, line_length) do
    case printed(ast, done, opts, line_length) do
      {:ok, printed} -> {:ok, printed}
      :error -> printed(keyword_keys(ast), done, opts, line_length)
    end
  end

  # Only the code a rewrite built is normalized, as `Code.quoted_to_algebra/2`
  # would the whole file: the rest is the parser's, which Elixir's printer
  # takes as it is, as `Code.format_string!/2` does. Normalizing the
  # parser's code changes how it prints: a keyword argument before a
  # do-block, `for x <- xs, uniq: true do`, comes back wrapped as a
  # literal list and prints as `[uniq: true] do` when a comment sits among
  # the arguments, and so the next run prints it back.
  defp printed(ast, done, opts, line_length) do
    ast = Enum.reduce(done, ast, &normalize_at(&2, &1, opts))
    {:ok, ast |> Code.Formatter.to_algebra(opts) |> render(line_length)}
  rescue
    _printer_error -> :error
  end

  defp normalize_at(ast, position, opts) do
    {:ok, code} = Positions.at(ast, position)
    {:ok, ast} = Positions.put(ast, position, Code.Normalizer.normalize(code, opts))
    ast
  end

  defp keyword_keys(ast) do
    Macro.prewalk(ast, fn
      list when is_list(list) ->
        Enum.map(list, fn
          {key, value} when is_atom(key) -> {{:__block__, [format: :keyword], [key]}, value}
          other -> other
        end)

      other ->
        other
    end)
  end

  defp render(doc, line_length) do
    case doc |> Inspect.Algebra.format(line_length) |> IO.iodata_to_binary() do
      "" -> ""
      formatted -> formatted <> "\n"
    end
  end

  # Elixir's printer does not always print what it is given: it prints
  # `(!if c, do: a, else: b) + 0` without parentheses, which parses as
  # `!((if ...) + 0)`. So the printed code is parsed back and compared
  # with the AST that was meant; if they differ, the file keeps its
  # original code.
  @doc false
  @spec printed_as?(String.t(), Macro.t(), keyword()) :: boolean()
  def printed_as?(printed, quoted, to_quoted_opts) do
    case Code.string_to_quoted(printed, to_quoted_opts) do
      {:ok, parsed} -> shape(parsed) == shape(quoted)
      {:error, _reason} -> false
    end
  end

  # The AST without metadata, and with the formatter's literal wrappers
  # removed, so code that prints the same compares equal.
  defp shape({:__block__, _meta, [single]}), do: shape(single)
  defp shape({form, _meta, args}), do: {shape(form), shape(args)}
  defp shape({left, right}), do: {shape(left), shape(right)}
  defp shape(list) when is_list(list), do: Enum.map(list, &shape/1)
  defp shape(other), do: other

  defp relation!(relation) when relation in [:same, :raises], do: relation

  defp relation!(relation) do
    raise ArgumentError,
          "expected the :relation option of :burnish to be :same or :raises, got: " <>
            inspect(relation)
  end

  @doc false
  @spec rewrite(Macro.t(), [Burnish.Check.rule()], [map()], Fusion.relation()) ::
          {Macro.t(), [Positions.position()]}
  def rewrite(forms, rules \\ @rules, comments \\ [], relation \\ :same) do
    aliased = Positions.aliased(forms)
    names = aliased ++ Positions.locals(forms)

    ctx = %{
      rules: rules,
      comments: Enum.map(comments, & &1.line),
      aliased: aliased,
      relation: relation
    }

    passes(forms, names, ctx, [])
  end

  # A pass leaves alone the parts of what it rewrote, though a rewrite may
  # keep them (`Enum.map_join(xs, "", fn ys -> Enum.join(ys, "") end)`
  # drops the outer `""` and moves the function, inner call and all, to
  # another argument), so passes run until one rewrites nothing, as a
  # second run of the formatter would otherwise. Each rewrite makes its
  # expression lighter, and so the file, so the passes end. A rewrite
  # moves no code outside its own position: the positions done stay
  # those of the code the passes built, less those a later rewrite
  # replaced, and those within one done before are part of it.
  defp passes(ast, names, ctx, done) do
    case pass(ast, names, ctx) do
      {ast, []} ->
        {ast, done}

      {ast, new} ->
        kept = Enum.reject(done, fn old -> Enum.any?(new, &List.starts_with?(old, &1)) end)
        new = Enum.reject(new, fn p -> Enum.any?(kept, &List.starts_with?(p, &1)) end)
        passes(ast, names, ctx, new ++ kept)
    end
  end

  defp pass(forms, names, ctx) do
    # Each position comes before those within it, so an expression is
    # tried whole before its parts, and once rewritten its old parts'
    # positions no longer name code the file holds. A rewrite lands only
    # at a position `positions/1` gives for the code as it stands, which
    # the laws prove evaluated: the positions come from the code as the
    # pass starts, and the check keeps an earlier rewrite from moving one.
    forms
    |> Positions.positions(names)
    |> Enum.reduce({forms, []}, fn position, {ast, done} ->
      if Enum.any?(done, &List.starts_with?(position, &1)) do
        {ast, done}
      else
        with {:ok, expr} <- Positions.at(ast, position),
             {:ok, new} <- simplify(expr, Map.put(ctx, :discarded?, discarded?(ast, position))),
             true <- position in Positions.positions(ast, names),
             {:ok, ast} <- Positions.put(ast, position, new) do
          {ast, [position | done]}
        else
          _unchanged -> {ast, done}
        end
      end
    end)
  end

  # A rewrite is kept only when the code it prints is smaller, as the
  # core may be smaller where the code is not: `if !c do x end` has an
  # implicit `else: nil`, so `if c do nil else x end` is no gain. And an
  # expression holding a comment is left alone: the comment stays on its
  # line, so a rewrite that moves or drops code moves it away from the
  # code it describes. A term no rule changed may still print smaller, as
  # a `cond` of one condition prints as an `if`. Only the engine's steps
  # are used, not the term it claims they give: `Rewrite.rewrite/2`
  # replays them and validates what it prints. Under a relation looser
  # than `:same` the expression is first fused as that relation allows
  # (`Fusion.fuse/2`), which `Rewrite.rewrite/2` takes as the original:
  # that step is trusted as `Burnish.Lower`'s own fusion is, by the laws
  # of the functions it calls rather than by a replay.
  defp simplify(ast, ctx) do
    with false <- holds_comment?(ast, ctx.comments),
         false <- calls_aliased?(ast, ctx.aliased),
         fused = Fusion.fuse(ast, ctx.relation),
         {:ok, core} <- Lower.lower(fused),
         %{steps: steps, checked?: true} <- Simplify.simplify(core, rules: ctx.rules),
         {:ok, raised} <- Rewrite.rewrite(fused, steps),
         false <- statement_operand?(raised),
         true <- if_operands(raised) <= if_operands(ast),
         true <- keeps_clauses?(ast, raised),
         true <- keeps_statement?(ast, raised, ctx.discarded?),
         true <- weight(raised) < weight(ast) do
      {:ok, raised}
    else
      _ -> :error
    end
  end

  # Whether the expression at `position` is a statement whose value is
  # thrown away: one of a block's expressions other than its last. A
  # position names a list cell's head by 0 and its tail by 1, so such an
  # expression is the head of a cell with more after it, reached from the
  # block's arguments (its element 2) by tails alone.
  defp discarded?(ast, position) do
    with [0 | cell] <- Enum.reverse(position),
         {:ok, [_expr, _next | _rest]} <- Positions.at(ast, Enum.reverse(cell)),
         {_tails, [2 | block]} <- Enum.split_while(cell, &(&1 == 1)),
         {:ok, {:__block__, _meta, [_ | _]}} <- Positions.at(ast, Enum.reverse(block)) do
      true
    else
      _other -> false
    end
  end

  # A conditional whose value is thrown away is run for what its branches
  # do, and stays a conditional: as `x == [] && insert(x)`, it would read
  # as a value someone forgot to use.
  defp keeps_statement?(ast, raised, true), do: not conditional?(ast) or conditional?(raised)
  defp keeps_statement?(_ast, _raised, false), do: true

  defp conditional?({form, _meta, [_ | _]}) when form in [:if, :unless, :case, :cond], do: true
  defp conditional?(_ast), do: false

  # Whether `ast` calls a module by a name the file aliases to another:
  # `Burnish.Core.returns_boolean?/1` takes `Map.has_key?(m, k)` for
  # Elixir's, which returns a boolean.
  defp calls_aliased?(ast, aliased) do
    {_ast, found?} =
      Macro.prewalk(ast, false, fn
        {:., _meta, [{:__aliases__, _alias_meta, [name]}, _fun]} = node, found ->
          {node, found or name in aliased}

        node, found ->
          {node, found}
      end)

    found?
  end

  # Whether `ast` has a block of several expressions as an operator's
  # operand. A block is statements, fine as a branch of an `if`, but a
  # rewrite that makes it an operand of `&&` prints it in parentheses.
  defp statement_operand?({op, _meta, args}) when op in @operators and is_list(args),
    do: Enum.any?(args, &(statements?(&1) or statement_operand?(&1)))

  defp statement_operand?({form, _meta, args}) when is_list(args),
    do: statement_operand?(form) or Enum.any?(args, &statement_operand?/1)

  defp statement_operand?({a, b}), do: statement_operand?(a) or statement_operand?(b)
  defp statement_operand?(list) when is_list(list), do: Enum.any?(list, &statement_operand?/1)
  defp statement_operand?(_leaf), do: false

  defp statements?({:__block__, _meta, [_first, _second | _rest]}), do: true
  defp statements?(_ast), do: false

  # Whether a `cond` of several conditions is printed as a `cond` of as
  # many clauses: merging clauses with one body (`a -> 3; b -> 3` into
  # `a || b -> 3`), or a `cond` into `||`s, undoes a layout the author
  # chose clause by clause.
  defp keeps_clauses?({:cond, _meta, [[{_k, [_, _, _ | _] = clauses}]]}, raised) do
    case raised do
      {:cond, _raised_meta, [[{_rk, raised_clauses}]]} ->
        length(raised_clauses) == length(clauses)

      _other ->
        false
    end
  end

  defp keeps_clauses?(_ast, _raised), do: true

  # How many `if`s and `unless`es `ast` has as an operator's operand. Each
  # prints as a block in the middle of an expression (`a || if b do ...
  # end`), which a rewrite may keep but not make: turning a `cond` into
  # `||`s can leave its last clauses as one.
  defp if_operands(ast) do
    {_ast, count} =
      Macro.prewalk(ast, 0, fn
        {op, _meta, args} = node, count when op in @block_operators and is_list(args) ->
          {node, count + Enum.count(args, &nested_if?/1)}

        node, count ->
          {node, count}
      end)

    count
  end

  # Whether a comment lies within the lines `ast` spans. A comment at the
  # end of a single line follows all of its code, wherever that moves.
  defp holds_comment?(ast, comments) do
    case lines(ast, []) do
      [] ->
        false

      lines ->
        {first, last} = Enum.min_max(lines)
        first < last and Enum.any?(comments, &(&1 >= first and &1 <= last))
    end
  end

  defp lines({form, meta, args}, acc) when is_list(meta) do
    acc =
      Enum.reduce(meta, acc, fn
        {:line, line}, acc when is_integer(line) ->
          [line | acc]

        {key, inner}, acc when key in [:closing, :end, :end_of_expression] ->
          inner_line(inner, acc)

        _other, acc ->
          acc
      end)

    lines(args, lines(form, acc))
  end

  defp lines({a, b}, acc), do: lines(b, lines(a, acc))
  defp lines(list, acc) when is_list(list), do: Enum.reduce(list, acc, &lines/2)
  defp lines(_other, acc), do: acc

  defp inner_line(meta, acc) when is_list(meta) do
    case Keyword.get(meta, :line) do
      line when is_integer(line) -> [line | acc]
      _none -> acc
    end
  end

  defp inner_line(_meta, acc), do: acc

  # The nodes of `ast` as written, without the formatter's literal wrappers.
  # An empty list written as a literal weighs as any literal does, not as
  # the empty list of arguments it would otherwise be counted as, wrapped
  # or not (`element_weight/1`).
  defp weight({:__block__, _meta, [[]]}), do: 1
  defp weight({:__block__, _meta, [single]}), do: weight(single)
  # `unless` is an `if` over a negation, and weighs as one.
  defp weight({:unless, meta, args}), do: 1 + weight({:if, meta, args})
  # An `if` whose `do` branch is another `if` weighs one more than its
  # parts: nesting reads no simpler than the negation it saves, as when
  # turning a `cond` that starts with `not c` around would nest the rest
  # of it under `c`.
  defp weight({:if, _meta, [c, [{k, body} | rest]]}) do
    nested = if nested_if?(body), do: 1, else: 0
    nested + weight(:if) + weight([c, [{k, body} | rest]])
  end

  defp weight({_name, _meta, context}) when is_atom(context), do: 1
  defp weight({form, _meta, args}) when is_list(args), do: weight(form) + weight(args)
  defp weight({a, b}), do: weight(a) + weight(b)
  defp weight(list) when is_list(list), do: list |> Enum.map(&element_weight/1) |> Enum.sum()
  defp weight(_leaf), do: 1

  # An empty list among a list's elements, or a call's arguments, is the
  # literal `[]`, which a rewrite may build unwrapped, and weighs as one;
  # only a list of arguments is empty for no arguments.
  defp element_weight([]), do: 1
  defp element_weight(ast), do: weight(ast)

  defp nested_if?({:__block__, _meta, [single]}), do: nested_if?(single)
  defp nested_if?({form, _meta, [_c, [_ | _]]}) when form in [:if, :unless], do: true
  defp nested_if?(_body), do: false

  # Whether the file's calls cannot be told apart from macros by their
  # names: it overrides Kernel's imports, or calls an Elixir module
  # written as an atom (`:"Elixir.Foo".bar(...)`), which `Positions` would
  # take for an Erlang module. Elixir writes `x[key]` as a call to the
  # atom `Access`, a module of functions, and interpolation as one to
  # `Kernel`, which `Positions` refuses.
  defp opaque_calls?(forms) do
    {_ast, found?} =
      Macro.prewalk(forms, false, fn
        {:import, _meta, [{:__aliases__, _alias_meta, [:Kernel]}, _opts]} = ast, _found ->
          {ast, true}

        {:., _meta, [module, _fun]} = ast, found when is_atom(module) ->
          {ast, found or elixir_module?(module)}

        ast, found ->
          {ast, found}
      end)

    found?
  end

  defp elixir_module?(module) when module in [Access, Kernel], do: false
  defp elixir_module?(module), do: String.starts_with?(Atom.to_string(module), "Elixir.")
end
