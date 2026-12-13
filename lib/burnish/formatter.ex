defmodule Burnish.Formatter do
  @moduledoc """
  A `mix format` plugin that simplifies before it formats.

      # .formatter.exs
      [plugins: [Burnish.Formatter], inputs: ["{lib,test}/**/*.{ex,exs}"]]

  It claims `.ex` and `.exs` files, replacing Elixir's formatter for
  them: it parses as `Code.format_string!/2` does, simplifies each
  expression `Burnish.Lower` can lower, and prints the result with the
  file's comments. A file with nothing to simplify comes out exactly as
  Elixir's formatter prints it.

  Only expressions known to be evaluated are simplified, never patterns,
  guards, quoted code or the arguments of a call that may be a macro
  (`assert x == 4 + 45` quotes its expression in its failure message).
  `Burnish.Positions` decides which arguments are evaluated.

  Constant folding is left out: `60 + 60 + 345` says where `465` came
  from. The `:rules` option chooses from the rules `Burnish.Check`
  proves:

      [plugins: [Burnish.Formatter], burnish: [rules: [:add_zero, :if_not]]]

  The `:relation` option (`t:Burnish.Fusion.relation/0`) chooses what a
  rewrite keeps. Under the default, `:same`, it keeps every value,
  exception and call. `:raises` also lets a rewrite change which
  exception the code raises, what it calls before raising, and how a
  stream's calls interleave with a function's: it writes
  `xs |> Enum.map(f) |> Enum.join(", ")` as `xs |> Enum.map_join(", ", f)`,
  and indexes any subject with `Enum.with_index/2`. It never changes
  whether the code raises or what it returns, except on a stream whose
  elements depend on what the function does, which `Enum.with_index/1`
  runs to the end before the function sees any of it.
  A test's `assert_raise` tells those exceptions apart, so a
  `.formatter.exs` in `lib/` may choose `:raises` where the one in
  `test/` does not:

      [plugins: [Burnish.Formatter], burnish: [relation: :raises]]

  The `:exclude` option names paths, relative to the project root (in an
  umbrella, the app's directory), whose
  files burnish formats as Elixir's formatter does without rewriting
  them: test fixtures written in one shape on purpose, say.

      [plugins: [Burnish.Formatter], burnish: [exclude: ["test/fixtures"]]]
  """

  @behaviour Mix.Tasks.Format

  alias Burnish.{Core, Fusion, Lower, Positions, Rewrite, Simplify}

  # Kernel's forms that bind or read their caller's variables by name.
  @scoping [:destructure, :binding, :var!]

  # Off by default: rules that decide by a literal, as a literal condition
  # is often a deliberate switch, and rules that remove a probable mistake,
  # as a formatter should not hide what a linter would flag.
  @off [
    # `1 + 2`: `60 + 60 + 345` says where `465` came from.
    :fold_add,
    # `if true`, `false && x`, `true || x`.
    :if_lit,
    :and_lit,
    :or_lit,
    # `x - x`, `x == x`, `x != x`, `a && a`, `a || a`.
    :sub_same,
    :eq_same,
    :ne_same,
    :and_same,
    :or_same
  ]

  @rules Burnish.Check.rules() -- @off

  @doc "The rules `format/2` uses unless `:rules` names others."
  @spec default_rules() :: [Burnish.Check.rule()]
  def default_rules, do: @rules

  # The operators the core models, whose operands a rewrite may build.
  @operators [:+, :-, :*, :==, :!=, :<, :>, :<=, :>=, :!, :&&, :||]
  @block_operators @operators ++ [:and, :or, :not]

  @impl true
  def features(_opts), do: [extensions: [".ex", ".exs"]]

  @impl true
  def format(contents, opts) do
    {line_length, opts} = Keyword.pop(opts, :line_length, 98)
    {burnish, opts} = Keyword.pop(opts, :burnish, [])
    burnish = options!(burnish)
    rules = rules!(Keyword.get(burnish, :rules, @rules))
    relation = relation!(Keyword.get(burnish, :relation, :same))
    excluded? = excluded?(Keyword.get(opts, :file), exclude!(Keyword.get(burnish, :exclude, [])))

    to_quoted_opts =
      [
        unescape: false,
        literal_encoder: &{:ok, {:__block__, &2, [&1]}},
        token_metadata: true,
        emit_warnings: false
      ] ++ opts

    {forms, comments} = Code.string_to_quoted_with_comments!(contents, to_quoted_opts)

    {rewritten, done} =
      if excluded? or opaque_calls?(forms),
        do: {forms, []},
        else: rewrite(forms, rules, comments, relation)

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

  # Elixir's printer raises on a keyword argument with plain atom keys
  # (as `Burnish.Lower` builds an `if`) where a do-block cannot go, such
  # as a map value. Parser-style keys print there as `do:`, but print
  # every do-block as `do:`, so they are the second try.
  defp print(ast, done, opts, line_length) do
    case printed(ast, done, opts, line_length) do
      {:ok, printed} -> {:ok, printed}
      :error -> printed(keyword_keys(ast), done, opts, line_length)
    end
  end

  # Only the code a rewrite built is normalized, not the whole file as
  # `Code.quoted_to_algebra/2` would: normalizing the parser's code
  # changes how it prints. `for x <- xs, uniq: true do` with a comment
  # among the arguments would print as `[uniq: true] do`.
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

  # Elixir's printer prints `(!if c, do: a, else: b) + 0` without
  # parentheses, which parses as `!((if ...) + 0)`, so the printed code
  # is parsed back and compared.
  @doc false
  @spec printed_as?(String.t(), Macro.t(), keyword()) :: boolean()
  def printed_as?(printed, quoted, to_quoted_opts) do
    case Code.string_to_quoted(printed, to_quoted_opts) do
      {:ok, parsed} -> shape(parsed) == shape(quoted)
      {:error, _reason} -> false
    end
  end

  # Drops metadata and literal wrappers, so code that prints the same
  # compares equal.
  defp shape({:__block__, _meta, [single]}), do: shape(single)
  defp shape({form, _meta, args}), do: {shape(form), shape(args)}
  defp shape({left, right}), do: {shape(left), shape(right)}
  defp shape(list) when is_list(list), do: Enum.map(list, &shape/1)
  defp shape(other), do: other

  @options [:rules, :relation, :exclude]

  defp options!(burnish) when is_list(burnish) do
    case Enum.reject(burnish, &match?({key, _value} when key in @options, &1)) do
      [] ->
        burnish

      unknown ->
        raise ArgumentError,
              "expected the :burnish options to be among #{inspect(@options)}, got: " <>
                inspect(unknown)
    end
  end

  defp options!(burnish) do
    raise ArgumentError,
          "expected the :burnish option to be a keyword list, got: " <> inspect(burnish)
  end

  defp rules!(rules) when is_list(rules) do
    case rules -- Burnish.Check.rules() do
      [] ->
        rules

      unknown ->
        raise ArgumentError,
              "expected the :rules option of :burnish to name rules of Burnish.Check.rules/0, " <>
                "got unknown rules: " <> inspect(unknown)
    end
  end

  defp rules!(rules) do
    raise ArgumentError,
          "expected the :rules option of :burnish to be a list of rules, got: " <> inspect(rules)
  end

  defp relation!(relation) when relation in [:same, :raises], do: relation

  defp relation!(relation) do
    raise ArgumentError,
          "expected the :relation option of :burnish to be :same or :raises, got: " <>
            inspect(relation)
  end

  defp exclude!(paths) when is_list(paths) do
    if Enum.all?(paths, &is_binary/1), do: paths, else: exclude_error!(paths)
  end

  defp exclude!(paths), do: exclude_error!(paths)

  defp exclude_error!(paths) do
    raise ArgumentError,
          "expected the :exclude option of :burnish to be a list of paths, got: " <>
            inspect(paths)
  end

  # `mix format` names the file it formats; a string given to
  # `Code.format_string!/2` has none, and is never excluded.
  defp excluded?(nil, _paths), do: false

  # Mix gives a plugin the file but not the root of the `.formatter.exs`
  # that configured it, which in an umbrella is an app's directory, not
  # the working one. A path counts from either: excluding more only
  # rewrites less.
  defp excluded?(file, paths) do
    path = Path.expand(file)
    roots = Enum.uniq([File.cwd!(), formatter_root(Path.dirname(path))])

    Enum.any?(roots, fn root ->
      parts = path |> Path.relative_to(root) |> Path.split()
      Enum.any?(paths, &List.starts_with?(parts, Path.split(&1)))
    end)
  end

  defp formatter_root(dir) do
    parent = Path.dirname(dir)

    cond do
      File.exists?(Path.join(dir, ".formatter.exs")) -> dir
      parent == dir -> File.cwd!()
      true -> formatter_root(parent)
    end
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
      scoping: @scoping ++ Positions.macros(forms),
      relation: relation
    }

    passes(forms, names, ctx, [])
  end

  # A pass skips the parts of what it rewrote, though a rewrite may keep
  # them (`Enum.map_join(xs, "", fn ys -> Enum.join(ys, "") end)` moves
  # the inner call to another argument), so passes run until one rewrites
  # nothing; otherwise a second formatter run would change the file. Each
  # rewrite makes the file lighter, so the passes end. A rewrite moves no
  # code outside its own position, so `done` stays the positions of code
  # the passes built.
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
    # An expression is tried whole before its parts. The positions come
    # from the code as the pass starts, so a rewrite lands only where
    # `positions/2` still gives the position for the code as it stands,
    # which the laws prove evaluated.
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

  # A rewrite is kept only when the printed code is smaller, as the core
  # may be smaller where the code is not: `if !c do x end` has an
  # implicit `else: nil`. An expression holding a comment is left alone,
  # since the comment stays on its line while the code moves. Only the
  # engine's steps are used: `Rewrite.rewrite/2` replays them and
  # validates what it prints. Under `:raises` the expression is first
  # fused (`Fusion.fuse/2`), which `Rewrite.rewrite/2` takes as the
  # original; like `Burnish.Lower`'s own fusion, that step is trusted by
  # the laws of the functions it calls rather than by a replay.
  defp simplify(ast, ctx) do
    with false <- holds_comment?(ast, ctx.comments),
         false <- calls_aliased?(ast, ctx.aliased),
         false <- scoping?(ast, ctx.scoping),
         fused = Fusion.fuse(ast, ctx.relation),
         {:ok, core} <- Lower.lower(fused),
         %{steps: steps, checked?: true} <- Simplify.simplify(core, rules: ctx.rules),
         {:ok, raised} <- Rewrite.rewrite(fused, steps),
         false <- statement_operand?(raised),
         true <- if_operands(raised) <= if_operands(ast),
         true <- mixed_junctions(raised) <= mixed_junctions(ast),
         true <- bare_withs(raised) <= bare_withs(ast),
         true <- unhappy_withs(raised) <= unhappy_withs(ast),
         true <- negated_conditions(raised) <= negated_conditions(ast),
         true <- piped_generators(raised) <= piped_generators(ast),
         true <- long_operands(raised) <= long_operands(ast),
         true <- cond_clauses(raised) == cond_clauses(ast),
         true <- keeps_statement?(ast, raised, ctx.discarded?),
         true <- weight(raised) < weight(ast) do
      {:ok, raised}
    else
      _ -> :error
    end
  end

  # A block expression other than the last: the head (0) of a cell with
  # more after it, reached from the block's arguments (element 2) by
  # tails (1) alone.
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

  # A discarded conditional is run for its branches' effects and stays a
  # conditional: `x == [] && insert(x)` would read as an unused value.
  defp keeps_statement?(ast, raised, true), do: not conditional?(ast) or conditional?(raised)
  defp keeps_statement?(_ast, _raised, false), do: true

  defp conditional?({form, _meta, [_ | _]}) when form in [:if, :unless, :case, :cond, :with],
    do: true

  defp conditional?(_ast), do: false

  # `Burnish.Core.returns_boolean?/1` takes `Map.has_key?(m, k)` for
  # Elixir's, so an aliased `Map` must not reach it.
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

  # The core takes a call to read only the variables it names and to bind
  # none, so code that may read or bind its caller's variables some other
  # way is left alone: `destructure/2` binds, `binding/0` and `__ENV__`
  # read every variable, and a macro may do either with `var!/1`. A
  # macro the file defines is known by name; one imported from another
  # module is not (`docs/how-it-works.md`).
  defp scoping?(ast, names) do
    {_ast, found?} =
      Macro.prewalk(ast, false, fn
        {:__ENV__, _meta, context} = node, _found when is_atom(context) ->
          {node, true}

        {{:., _dot, [_module, name]}, _meta, args} = node, found when is_list(args) ->
          {node, found or name in names}

        {name, _meta, args} = node, found when is_atom(name) and is_list(args) ->
          {node, found or name in names}

        node, found ->
          {node, found}
      end)

    found?
  end

  # A block of statements is fine as an `if` branch, but as an operand of
  # `&&` it prints in parentheses.
  defp statement_operand?({op, _meta, args}) when op in @operators and is_list(args),
    do: Enum.any?(args, &(statements?(&1) or statement_operand?(&1)))

  defp statement_operand?({form, _meta, args}) when is_list(args),
    do: statement_operand?(form) or Enum.any?(args, &statement_operand?/1)

  defp statement_operand?({a, b}), do: statement_operand?(a) or statement_operand?(b)
  defp statement_operand?(list) when is_list(list), do: Enum.any?(list, &statement_operand?/1)
  defp statement_operand?(_leaf), do: false

  defp statements?({:__block__, _meta, [_first, _second | _rest]}), do: true
  defp statements?(_ast), do: false

  # Merging clauses with one body (`a -> 3; b -> 3` into `a || b -> 3`),
  # or a `cond` into `||`s, undoes a layout the author chose clause by
  # clause. The clauses of every `cond` of several conditions are counted,
  # wherever it is in the expression, so one inside a `with` or a `case`
  # clause (argus's `Prebuilt.musl_target/0`) keeps its clauses too. A
  # `cond` of one condition and a `true` reads as the `if` it may become.
  defp cond_clauses(ast) do
    {_ast, count} =
      Macro.prewalk(ast, 0, fn
        {:cond, _meta, [[{_do, [_, _, _ | _] = clauses}]]} = node, count ->
          {node, count + length(clauses)}

        node, count ->
          {node, count}
      end)

    count
  end

  # Each `if` or `unless` operand prints as a block mid-expression
  # (`a || if b do ... end`), which a rewrite may keep but not make:
  # turning a `cond` into `||`s can leave its last clauses as one.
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

  # A `with` reads as matches that each bind what comes after; one whose
  # clauses bind nothing (`with nil <- find(x)`) reads as a test of
  # values, which the `case` it came from showed better.
  defp bare_withs(ast) do
    {_ast, count} =
      Macro.prewalk(ast, 0, fn
        {:with, _meta, [_ | _] = args} = node, count ->
          bare = if Enum.any?(args, &binding_clause?/1), do: 0, else: 1
          {node, count + bare}

        node, count ->
          {node, count}
      end)

    count
  end

  # A `with` reads as the steps of a success: each clause matches
  # `{:ok, ...}` and anything else is passed on. One that matches an error
  # (`with {:error, reason} <- query(x)`) or a shape (`with {line, _} <-
  # location(t)`) reads backwards, and the `case` it came from showed both
  # sides. A rewrite may keep such clauses but not make them.
  defp unhappy_withs(ast) do
    {_ast, count} =
      Macro.prewalk(ast, 0, fn
        {:with, _meta, [_ | _] = args} = node, count ->
          {node, count + Enum.count(args, &unhappy_clause?/1)}

        node, count ->
          {node, count}
      end)

    count
  end

  defp unhappy_clause?({:<-, _meta, [pattern, _value]}), do: not ok_tuple?(pattern)
  defp unhappy_clause?(_arg), do: false

  # `{:ok, x}`, or a tuple that leads with one: kafka_ex's
  # `{{:ok, metadata}, state}` is a success with the state beside it.
  defp ok_tuple?({:__block__, _meta, [single]}), do: ok_tuple?(single)
  defp ok_tuple?({tag, _second}), do: ok?(tag) or ok_tuple?(tag)
  defp ok_tuple?({:{}, _meta, [tag | _rest]}), do: ok?(tag) or ok_tuple?(tag)
  defp ok_tuple?(_pattern), do: false

  defp ok?({:__block__, _meta, [single]}), do: ok?(single)
  defp ok?(tag), do: tag == :ok

  # Leaving out an `else: nil` costs a negation: `if valid?(x), do: nil,
  # else: reject(x)` as `if !valid?(x), do: reject(x)`. The author put
  # the case that does nothing first, and the `!` makes the condition
  # read the other way round. A comparison turns round without one
  # (`if x != :a`), which is fine. The conditions of `if`, `unless` and
  # `cond` are counted together, so a `cond` clause on `not x` may still
  # become an `if not x`: a rewrite may move a negated condition but not
  # make one.
  defp negated_conditions(ast) do
    {_ast, count} =
      Macro.prewalk(ast, 0, fn
        {form, _meta, [condition | _]} = node, count when form in [:if, :unless] ->
          {node, count + negations([condition])}

        {:cond, _meta, [[{_do, clauses}]]} = node, count when is_list(clauses) ->
          {node, count + negations(for {:->, _arrow, [[c], _body]} <- clauses, do: c)}

        node, count ->
          {node, count}
      end)

    count
  end

  defp negations(conditions), do: Enum.count(conditions, &negation?/1)

  defp negation?({:__block__, _meta, [single]}), do: negation?(single)
  defp negation?({op, _meta, [_operand]}) when op in [:!, :not], do: true
  defp negation?(_condition), do: false

  # A pipe that led into a reduce reads top to bottom, but as a `for`'s
  # generator it prints between `<-` and the filter, split over lines
  # (ex_doc's `copy_assets/2`). A rewrite may keep such a generator but
  # not make one.
  defp piped_generators(ast) do
    {_ast, count} =
      Macro.prewalk(ast, 0, fn
        {:for, _meta, args} = node, count when is_list(args) ->
          {node, count + Enum.count(args, &piped_generator?/1)}

        node, count ->
          {node, count}
      end)

    count
  end

  defp piped_generator?({:<-, _meta, [_pattern, {:|>, _pipe_meta, [_, _]}]}), do: true
  defp piped_generator?(_arg), do: false

  defp binding_clause?({:<-, _meta, [pattern, _value]}) do
    case Lower.pattern(pattern) do
      {:ok, core} -> Core.names(core, []) != []
      :error -> true
    end
  end

  defp binding_clause?(_arg), do: false

  # `c && x` with a boolean `c` returns `false` or `x`, a value of two
  # kinds where the `if` it came from read as a choice: `ok? && insert(x)`
  # or `valid? || {:error, :invalid}`. A rewrite may keep such junctions
  # but not make them. `user && user.name` and `opts || []` are fine, as
  # their left operand is a value, and so is `ok? && flag`, as a variable
  # may well hold a boolean.
  defp mixed_junctions(ast) do
    {_ast, count} =
      Macro.prewalk(ast, 0, fn
        {op, _meta, [a, b]} = node, count when op in [:&&, :||, :and, :or] ->
          mixed = if booleanish?(a) and valued?(b), do: 1, else: 0
          {node, count + mixed}

        node, count ->
          {node, count}
      end)

    count
  end

  # Code that gives a boolean by its form, the core's analysis, or its
  # name (`ok?`, `is_list`, `Map.has_key?`).
  defp booleanish?({:__block__, _meta, [single]}), do: booleanish?(single)
  defp booleanish?(literal) when literal in [true, false, nil], do: true

  defp booleanish?({op, _meta, [a, b]}) when op in [:&&, :||, :and, :or],
    do: booleanish?(a) and booleanish?(b)

  defp booleanish?({op, _meta, [_a, _b]}) when op in [:in, :===, :!==, :=~], do: true
  defp booleanish?({op, _meta, [_a]}) when op in [:!, :not], do: true

  defp booleanish?({{:., _dot, [_target, name]}, _meta, args} = code)
       when is_atom(name) and is_list(args),
       do: predicate_name?(name) or lowers_boolean?(code)

  defp booleanish?({name, _meta, args} = code) when is_atom(name) and is_list(args),
    do: predicate_name?(name) or lowers_boolean?(code)

  defp booleanish?(code), do: lowers_boolean?(code)

  # Code that is no boolean by its look: anything but a variable, a
  # module attribute, a field, or code that `booleanish?/1` takes.
  defp valued?({:__block__, _meta, [single]}), do: valued?(single)
  defp valued?({name, _meta, context}) when is_atom(name) and is_atom(context), do: false
  defp valued?({:@, _meta, [_attribute]}), do: false

  defp valued?({{:., _dot, [_target, _field]}, meta, []}),
    do: not Keyword.get(meta, :no_parens, false)

  defp valued?(code), do: not booleanish?(code)

  defp predicate_name?(name) do
    text = Atom.to_string(name)
    String.ends_with?(text, "?") or String.starts_with?(text, "is_")
  end

  defp lowers_boolean?(code) do
    case Lower.lower(code) do
      {:ok, term} -> Core.boolean?(term)
      :error -> false
    end
  end

  # An `if` whose branch runs over several lines reads better than a
  # junction whose operand does: `a && <eight lines>`. Measured on each
  # operand printed alone, at the left margin.
  defp long_operands(ast) do
    {_ast, count} =
      Macro.prewalk(ast, 0, fn
        {op, _meta, [a, b]} = node, count when op in [:&&, :||, :and, :or] ->
          long = if multiline?(a) or multiline?(b), do: 1, else: 0
          {node, count + long}

        node, count ->
          {node, count}
      end)

    count
  end

  defp multiline?(code), do: code |> Macro.to_string() |> String.contains?("\n")

  # A comment at the end of a single line follows all of its code,
  # wherever that moves.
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

  # Nodes as written, without literal wrappers. A literal `[]` weighs one,
  # wrapped or not (`element_weight/1`), not as an empty argument list.
  defp weight({:__block__, _meta, [[]]}), do: 1
  defp weight({:__block__, _meta, [single]}), do: weight(single)
  # `unless` is an `if` over a negation.
  defp weight({:unless, meta, args}), do: 1 + weight({:if, meta, args})
  # Nesting an `if` in a `do` weighs one more: it reads no simpler than
  # the negation it saves, as when flipping a `cond` that starts with
  # `not c` would nest the rest under `c`.
  defp weight({:if, _meta, [c, [{k, body} | rest]]}) do
    nested = if nested_if?(body), do: 1, else: 0
    nested + weight(:if) + weight([c, [{k, body} | rest]])
  end

  defp weight({_name, _meta, context}) when is_atom(context), do: 1
  defp weight({form, _meta, args}) when is_list(args), do: weight(form) + weight(args)
  defp weight({a, b}), do: weight(a) + weight(b)
  defp weight(list) when is_list(list), do: list |> Enum.map(&element_weight/1) |> Enum.sum()
  defp weight(_leaf), do: 1

  # An empty element is the literal `[]`, which a rewrite may build
  # unwrapped.
  defp element_weight([]), do: 1
  defp element_weight(ast), do: weight(ast)

  defp nested_if?({:__block__, _meta, [single]}), do: nested_if?(single)
  defp nested_if?({form, _meta, [_c, [_ | _]]}) when form in [:if, :unless], do: true
  defp nested_if?(_body), do: false

  # The file's calls cannot be told from macros by name when it overrides
  # Kernel's imports or calls an Elixir module written as an atom
  # (`:"Elixir.Foo".bar(...)`), which `Positions` would take for an
  # Erlang module. `x[key]` calls the atom `Access`, a module of
  # functions, and interpolation calls `Kernel`, which `Positions` refuses.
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
