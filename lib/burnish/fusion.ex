defmodule Burnish.Fusion do
  @moduledoc """
  Pipelines that a standard function's own definition writes as one call.

  For anything but a map, `Map.new(xs, f)` is defined as
  `:maps.from_list(Enum.map(xs, f))`, and `Map.new/1` and
  `Enum.into(list, %{})` of a list as `:maps.from_list(list)`. So
  `xs |> Enum.map(f) |> Map.new()` and `Enum.into(Enum.map(xs, f), %{})`
  run the same code as `Map.new(xs, f)`, whatever `xs` and `f` are. On a
  map, `Map.new/2` walks it with `:maps.iterator/1`, which visits its
  pairs in the order `:maps.to_list/1` gives, the order `Enum.map/2`
  enumerates. `test/laws/fusion_test.exs` proves this from the modules'
  own code.

  Sets alike: `MapSet.new(xs, f)` is `Enum.map(xs, f)` then
  `:sets.from_list/2` on any `xs`, as are `MapSet.new/1` and
  `Enum.into(_, MapSet.new())` of a list, so `MapSet.new(Enum.map(xs, f))`
  becomes `MapSet.new(xs, f)` (`test/laws/sets_test.exs`).

  `Map.new/2` requires a function of one argument even when `xs` is
  empty and `Enum.map/2` calls nothing, so `f` must be one by its syntax:
  an `fn` whose clauses each take one argument, a capture of a named
  function of arity one, or a capture whose only placeholder is `&1`. The
  modules must be named as written (`Map`, `MapSet` and `Enum` for
  Elixir's); `Burnish.Formatter` keeps the claim that the file aliases no
  other module to any of them.

  `fuse/2` takes the relation the rewrite keeps. Under `:same`, which
  `Burnish.Lower` uses, it is `fuse/1`. Under `:raises` it also writes
  `xs |> Enum.map(f) |> Enum.join(joiner)` as
  `xs |> Enum.map_join(joiner, f)`. That returns what the pipeline
  returns and raises whenever it raises, but not always the same
  exception or after the same calls: the pipeline calls `f` on every
  element before converting any result to a string, while
  `Enum.map_join/3` converts each result as `f` returns it. The joiner
  must be a literal string, as the pipeline evaluates it after calling
  `f` and `Enum.map_join/3` before.

  `Enum.map(Enum.with_index(xs), fn {x, i} -> body end)` becomes
  `Enum.with_index(xs, fn x, i -> body end)`, for a single clause taking
  a pair of distinct variables, which binds them as before. On a proper
  list both call the function on each element and index in turn
  (`test/laws/indexed_test.exs`). On anything else the rewrite calls it
  as it enumerates, where the pipeline enumerates first: a stream's calls
  interleave with the function's, and an improper list raises after the
  function's first calls. So `fuse/1` takes only a subject known to be a
  proper list (a literal, or a call `list_calls/0` names), and `:raises`
  any subject. A stream whose elements depend on the function's effects
  then yields other elements: the one way `:raises` changes a value.

  Written as plain clauses and recursion, without `Enum`, so that Lynx
  translates it: `Burnish.Lower` lowers every call through `fuse/1`.
  """

  @typedoc """
  What a rewrite keeps: `:same` keeps every value, exception and call;
  `:raises` keeps every value and whether the code raises, but not which
  exception, the calls before it, or the order in which an enumeration's
  calls interleave with the function's. A stream whose elements depend
  on that order is the exception: its values can change too.
  """
  @type relation() :: :same | :raises

  @doc "The modules whose calls `fuse/1` reads and writes."
  @spec modules() :: [atom()]
  def modules, do: [:Enum, :Map, :MapSet, :String, :Tuple]

  @doc """
  The calls whose result `fuse/1` takes for a proper list when it indexes
  one, `String.split/2` only with a literal string other than `""` as
  its pattern. `test/laws/indexed_test.exs` proves each returns a proper
  list or raises.
  """
  @spec list_calls() :: [{atom(), atom(), arity()}]
  def list_calls, do: [{:String, :split, 2}, {:Tuple, :to_list, 1}]

  @doc """
  `code` as one call of `Map.new/2`, if it builds a map from what
  `Enum.map/2` returns with `Map.new/1` or `Enum.into(_, %{})`, nested
  or piped, and of `MapSet.new/2` for a set built with `MapSet.new/1` or
  `Enum.into(_, MapSet.new())`; `Enum.map/2` over `Enum.with_index/1` of
  a proper list as one call of `Enum.with_index/2`; `code` itself
  otherwise. A pipeline that starts from `xs`
  keeps its pipe: `xs |> Enum.map(f) |> Map.new()` becomes
  `xs |> Map.new(f)`.
  """
  @spec fuse(Macro.t()) :: Macro.t()
  def fuse({{:., _dot, [{:__aliases__, _alias, [:Map]}, :new]} = new, meta, [mapped]} = code),
    do: fused(mapped(mapped), new, meta, code)

  def fuse({{:., _dot, [{:__aliases__, _alias, [:MapSet]}, :new]} = new, meta, [mapped]} = code),
    do: fused(mapped(mapped), new, meta, code)

  def fuse(
        {{:., _dot, [{:__aliases__, _alias, [:Enum]}, :into]}, meta,
         [mapped, {{:., _new_dot, [{:__aliases__, _set_alias, [:MapSet]}, :new]} = new, _new, []}]} =
          code
      ),
      do: fused(mapped(mapped), new, meta, code)

  def fuse(
        {{:., dot, [{:__aliases__, alias_meta, [:Enum]}, :into]}, meta, [mapped, empty]} = code
      ),
      do: fused(empty_map(empty, mapped(mapped)), map_new(dot, alias_meta), meta, code)

  def fuse(
        {:|>, pipe,
         [mapped, {{:., _dot, [{:__aliases__, _alias, [:Map]}, :new]} = new, meta, []}]} =
          code
      ),
      do: piped(mapped(mapped), new, pipe, meta, code)

  def fuse(
        {:|>, pipe,
         [mapped, {{:., _dot, [{:__aliases__, _alias, [:MapSet]}, :new]} = new, meta, []}]} =
          code
      ),
      do: piped(mapped(mapped), new, pipe, meta, code)

  def fuse(
        {:|>, pipe,
         [
           mapped,
           {{:., _dot, [{:__aliases__, _alias, [:Enum]}, :into]}, meta,
            [{{:., _new_dot, [{:__aliases__, _set_alias, [:MapSet]}, :new]} = new, _new, []}]}
         ]} = code
      ),
      do: piped(mapped(mapped), new, pipe, meta, code)

  def fuse(
        {:|>, pipe,
         [mapped, {{:., dot, [{:__aliases__, alias_meta, [:Enum]}, :into]}, meta, [empty]}]} =
          code
      ),
      do: piped(empty_map(empty, mapped(mapped)), map_new(dot, alias_meta), pipe, meta, code)

  def fuse({{:., _dot, [{:__aliases__, _alias, [:Enum]}, :map]}, meta, [indexed, f]} = code),
    do: indexed(listed(with_index(indexed)), pairless(f), meta, code)

  def fuse(
        {:|>, pipe, [indexed, {{:., _dot, [{:__aliases__, _alias, [:Enum]}, :map]}, meta, [f]}]} =
          code
      ),
      do: piped_indexed(listed(with_index(indexed)), pairless(f), pipe, meta, code)

  def fuse(code), do: code

  @doc """
  `code` as `fuse/1` writes it, then as the formatter rewrites it: a
  `case` on `Map.fetch/2` that gives the value found or a literal as one
  call of `Map.get/3`, and a list `Enum.reduce/3` conses up from `[]` and
  `Enum.reverse/1` turns around as `Enum.map/2`, or as a `for` with a
  filter where one branch of the step skips the element, and one that
  counts with `Map.update/4` as `Enum.frequencies_by/2` or
  `Enum.frequencies/1`, as is a count of what `Enum.map/2` returns. These
  run until none applies. `Burnish.Lower`
  keeps `fuse/1`, which makes calls canonical; these rewrite more than a
  call. Under `:raises`, also a string joined from what `Enum.map/2`
  returns as one call of `Enum.map_join/3`, nested or piped, with a
  literal string or no joiner, an indexed map as one call of
  `Enum.with_index/2` on any subject, and lists appended per key with
  `Map.update/4` as `Enum.group_by/3`.
  """
  @spec fuse(Macro.t(), relation()) :: Macro.t()
  def fuse(code, :same), do: settled(fuse(code))
  def fuse(code, :raises), do: grouped(join(index(settled(fuse(code)))))

  # Each rewrite makes the code smaller, so this ends; one can open the
  # way to another, as a count of what `Enum.map/2` returns.
  defp settled(code) do
    case rewritten(code) do
      ^code -> code
      rewritten -> settled(rewritten)
    end
  end

  # A literal default, as `Map.get/3` evaluates its default before it
  # looks the key up, where the `case` evaluates it only when the key is
  # missing.
  defp rewritten(
         {:case, _meta,
          [
            {{:., dot, [{:__aliases__, _alias, [:Map]} = map, :fetch]}, meta, [m, k]},
            [{key, [a, b]}]
          ]} =
           code
       ),
       do: got(do_key(key, either(fetched(a, b), fetched(b, a))), dot, map, meta, m, k, code)

  # A list built by consing onto the accumulator and then reversed is
  # the list of what each step consed, in order.
  defp rewritten(
         {{:., _dot, [{:__aliases__, _alias, [:Enum]}, :reverse]}, _meta, [reduced]} = code
       ),
       do: reversed(reduced(reduced), code)

  defp rewritten(
         {:|>, _pipe,
          [reduced, {{:., _dot, [{:__aliases__, _alias, [:Enum]}, :reverse]}, _meta, []}]} = code
       ),
       do: reversed(reduced(reduced), code)

  # Counting each step's key with `Map.update(acc, key, 1, &(&1 + 1))` is
  # `Enum.frequencies_by/2`, whose own step is that update.
  defp rewritten(
         {{:., dot, [{:__aliases__, _alias, [:Enum]} = enum, :reduce]}, meta, [xs, empty, f]} =
           code
       ),
       do: counted(empty_map(empty, counter(f)), dot, enum, meta, xs, nil, code)

  defp rewritten(
         {:|>, pipe,
          [xs, {{:., dot, [{:__aliases__, _alias, [:Enum]} = enum, :reduce]}, meta, [empty, f]}]} =
           code
       ),
       do: counted(empty_map(empty, counter(f)), dot, enum, meta, xs, pipe, code)

  # A count of what `Enum.map/2` returns is a count by the function.
  defp rewritten(
         {{:., dot, [{:__aliases__, _alias, [:Enum]} = enum, :frequencies]}, meta, [mapped]} =
           code
       ),
       do: fused(mapped(mapped), {:., dot, [enum, :frequencies_by]}, meta, code)

  defp rewritten(
         {:|>, pipe,
          [
            mapped,
            {{:., dot, [{:__aliases__, _alias, [:Enum]} = enum, :frequencies]}, meta, []}
          ]} = code
       ),
       do: piped(mapped(mapped), {:., dot, [enum, :frequencies_by]}, pipe, meta, code)

  defp rewritten(code), do: code

  # `fuse/1`'s `Enum.with_index/2` clauses for any subject.
  defp index({{:., _dot, [{:__aliases__, _alias, [:Enum]}, :map]}, meta, [indexed, f]} = code),
    do: indexed(with_index(indexed), pairless(f), meta, code)

  defp index(
         {:|>, pipe, [indexed, {{:., _dot, [{:__aliases__, _alias, [:Enum]}, :map]}, meta, [f]}]} =
           code
       ),
       do: piped_indexed(with_index(indexed), pairless(f), pipe, meta, code)

  defp index(code), do: code

  defp join(
         {{:., dot, [{:__aliases__, _alias, [:Enum]} = enum, :join]}, meta, [mapped | joiner]} =
           code
       ),
       do:
         joined(
           joiner(joiner, mapped(mapped)),
           map_join(dot, enum),
           moved(joiner, mapped),
           meta,
           code
         )

  defp join(
         {:|>, pipe,
          [mapped, {{:., dot, [{:__aliases__, _alias, [:Enum]} = enum, :join]}, meta, joiner}]} =
           code
       ),
       do:
         piped_join(
           joiner(joiner, mapped(mapped)),
           map_join(dot, enum),
           moved(joiner, mapped),
           pipe,
           meta,
           code
         )

  defp join(code), do: code

  # Appending each element's value to its key's list with `Map.update/4`
  # is `Enum.group_by/3`, which reverses the enumerable and prepends.
  # The key and the value are variables the element's pattern binds, so
  # calling them in the other order changes nothing; but a pattern the
  # element does not match raises a different exception, after the whole
  # enumeration, so only under `:raises`.
  defp grouped(
         {{:., dot, [{:__aliases__, _alias, [:Enum]} = enum, :reduce]}, meta, [xs, empty, f]} =
           code
       ),
       do: grouping(empty_map(empty, appender(f)), dot, enum, meta, xs, nil, code)

  defp grouped(
         {:|>, pipe,
          [xs, {{:., dot, [{:__aliases__, _alias, [:Enum]} = enum, :reduce]}, meta, [empty, f]}]} =
           code
       ),
       do: grouping(empty_map(empty, appender(f)), dot, enum, meta, xs, pipe, code)

  defp grouped(code), do: code

  defp joined({:call, xs, f}, map_join, joiner, meta, _code),
    do: {map_join, meta, [xs | joiner] ++ [f]}

  defp joined({:pipe, xs, f}, map_join, joiner, meta, _code),
    do: {:|>, meta, [xs, {map_join, meta, joiner ++ [f]}]}

  defp joined(_error, _map_join, _joiner, _meta, code), do: code

  defp piped_join({:call, xs, f}, map_join, joiner, _pipe, meta, _code),
    do: {map_join, meta, [xs | joiner] ++ [f]}

  defp piped_join({:pipe, xs, f}, map_join, joiner, pipe, meta, _code),
    do: {:|>, pipe, [xs, {map_join, meta, joiner ++ [f]}]}

  defp piped_join(_error, _map_join, _joiner, _pipe, _meta, code), do: code

  defp map_join(dot, enum), do: {:., dot, [enum, :map_join]}

  # Moves the joiner to the `Enum.map/2` call's line. Elixir's printer
  # puts a call's arguments one per line when one is on a later line
  # than the next, as a two-line pipeline's joiner would be.
  defp moved([{:__block__, meta, [string]}], mapped),
    do: [{:__block__, Keyword.put(meta, :line, map_line(mapped, meta[:line])), [string]}]

  defp moved(joiner, _mapped), do: joiner

  defp map_line({{:., _dot, [_enum, :map]}, meta, _args}, line),
    do: Keyword.get(meta, :line, line)

  defp map_line({:|>, _pipe, [_xs, mapped]}, line), do: map_line(mapped, line)
  defp map_line(_mapped, line), do: line

  # An interpolated joiner runs code, which the pipeline runs after `f`
  # and `Enum.map_join/3` before.
  defp joiner([], found), do: found
  defp joiner([{:__block__, _meta, [string]}], found) when is_binary(string), do: found
  defp joiner([string], found) when is_binary(string), do: found
  defp joiner(_joiner, _found), do: :error

  # Each helper below returns `found` or `:error`, deciding by patterns,
  # so that the proof that `fuse/1` returns follows each clause without
  # splitting on a boolean.
  defp mapped({{:., _dot, [{:__aliases__, _alias, [:Enum]}, :map]}, _meta, [xs, f]}),
    do: unary(f, {:call, xs, f})

  defp mapped(
         {:|>, _pipe, [xs, {{:., _dot, [{:__aliases__, _alias, [:Enum]}, :map]}, _meta, [f]}]}
       ),
       do: unary(f, {:pipe, xs, f})

  defp mapped(_code), do: :error

  defp fused({:call, xs, f}, new, meta, _code), do: {new, meta, [xs, f]}
  defp fused({:pipe, xs, f}, new, meta, _code), do: {:|>, meta, [xs, {new, meta, [f]}]}
  defp fused(_error, _new, _meta, code), do: code

  defp piped({:call, xs, f}, new, _pipe, meta, _code), do: {new, meta, [xs, f]}
  defp piped({:pipe, xs, f}, new, pipe, meta, _code), do: {:|>, pipe, [xs, {new, meta, [f]}]}
  defp piped(_error, _new, _pipe, _meta, code), do: code

  defp indexed({:call, xs, with_index}, {:fn, _meta, _clauses} = f, meta, _code),
    do: {with_index, meta, [xs, f]}

  defp indexed({:pipe, xs, with_index}, {:fn, _meta, _clauses} = f, meta, _code),
    do: {:|>, meta, [xs, {with_index, meta, [f]}]}

  defp indexed(_indexed, _f, _meta, code), do: code

  defp piped_indexed({:call, xs, with_index}, {:fn, _meta, _clauses} = f, _pipe, meta, _code),
    do: {with_index, meta, [xs, f]}

  defp piped_indexed({:pipe, xs, with_index}, {:fn, _meta, _clauses} = f, pipe, meta, _code),
    do: {:|>, pipe, [xs, {with_index, meta, [f]}]}

  defp piped_indexed(_indexed, _f, _pipe, _meta, code), do: code

  defp with_index(
         {{:., _dot, [{:__aliases__, _alias, [:Enum]}, :with_index]} = with_index, _meta, [xs]}
       ),
       do: {:call, xs, with_index}

  defp with_index(
         {:|>, _pipe,
          [
            xs,
            {{:., _dot, [{:__aliases__, _alias, [:Enum]}, :with_index]} = with_index, _meta, []}
          ]}
       ),
       do: {:pipe, xs, with_index}

  defp with_index(_code), do: :error

  # Where the subject is not a proper list, `Enum.with_index/2` calls
  # the function as it enumerates, and the pipeline only after: a
  # stream's calls interleave with the function's, and an improper
  # list raises after the function's first calls. Hence the subjects
  # `test/laws/indexed_test.exs` proves proper lists.
  defp listed({_tag, xs, _with_index} = found), do: list(xs, found)
  defp listed(error), do: error

  defp list({:__block__, _meta, [xs]}, found), do: proper(xs, found)
  defp list([], found), do: found
  defp list([_x | _rest] = xs, found), do: proper(xs, found)

  defp list({{:., _dot, [{:__aliases__, _alias, [:Tuple]}, :to_list]}, _meta, [_tuple]}, found),
    do: found

  defp list(
         {:|>, _pipe,
          [_tuple, {{:., _dot, [{:__aliases__, _alias, [:Tuple]}, :to_list]}, _meta, []}]},
         found
       ),
       do: found

  defp list(
         {{:., _dot, [{:__aliases__, _alias, [:String]}, :split]}, _meta, [_string, pattern]},
         found
       ),
       do: nonempty(pattern, found)

  defp list(
         {:|>, _pipe,
          [_string, {{:., _dot, [{:__aliases__, _alias, [:String]}, :split]}, _meta, [pattern]}]},
         found
       ),
       do: nonempty(pattern, found)

  defp list(_xs, _found), do: :error

  defp proper([{:|, _meta, _args}], _found), do: :error
  defp proper([_x | rest], found), do: proper(rest, found)
  defp proper([], found), do: found
  defp proper(_xs, _found), do: :error

  # `String.split/2` on `""` splits into graphemes, which the laws leave
  # out.
  defp nonempty({:__block__, _meta, [pattern]}, found), do: nonempty(pattern, found)
  defp nonempty("", _found), do: :error
  defp nonempty(pattern, found) when is_binary(pattern), do: found
  defp nonempty(_pattern, _found), do: :error

  # `fn {x, i} -> body end` as `fn x, i -> body end`. Each variable is
  # bound to what it was, so the body runs as it did, and the clause
  # matches every pair `Enum.with_index/1` gives: no guard, and two
  # distinct variables, as a repeated one would match only equal ones.
  defp pairless({:fn, meta, [{:->, arrow, [[{:__block__, _pair, [{x, i}]}], body]}]}),
    do: pair(meta, arrow, x, i, body)

  defp pairless({:fn, meta, [{:->, arrow, [[{x, i}], body]}]}), do: pair(meta, arrow, x, i, body)
  defp pairless(_f), do: :error

  defp pair(meta, arrow, {x, _x_meta, x_context} = xv, {i, _i_meta, i_context} = iv, body)
       when is_atom(x) and is_atom(x_context) and is_atom(i) and is_atom(i_context),
       do: distinct(x, i, {:fn, meta, [{:->, arrow, [[xv, iv], body]}]})

  defp pair(_meta, _arrow, _x, _i, _body), do: :error

  defp distinct(:_, :_, found), do: found
  defp distinct(same, same, _found), do: :error
  defp distinct(x, i, found), do: plain(x, plain(i, found))

  # `__MODULE__` and its kin look like variables, but in a pattern they
  # are the values they expand to, matching only those.
  @special_variables [:__MODULE__, :__DIR__, :__ENV__, :__CALLER__, :__STACKTRACE__]

  for name <- @special_variables do
    defp plain(unquote(name), _found), do: :error
  end

  defp plain(_name, found), do: found

  # A variable a pattern binds, outside the laws.
  defp variable?(name, context),
    do: is_atom(name) and is_atom(context) and name not in @special_variables

  defp got({:default, d}, dot, map, meta, m, k, _code),
    do: {{:., dot, [map, :get]}, meta, [m, k, d]}

  defp got(_error, _dot, _map, _meta, _m, _k, code), do: code

  defp do_key({:__block__, _meta, [:do]}, found), do: found
  defp do_key(:do, found), do: found
  defp do_key(_key, _found), do: :error

  defp either({:default, d}, _other), do: {:default, d}
  defp either(_error, other), do: other

  # `{:ok, v} -> v` and then `:error -> d`.
  defp fetched({:->, _ok_meta, [[ok], value]}, {:->, _error_meta, [[error], d]}),
    do: found(ok, value, missing(error, literal(d, {:default, d})))

  defp fetched(_a, _b), do: :error

  defp found({:__block__, _meta, [pair]}, value, default), do: found(pair, value, default)

  defp found({ok, {v, _meta, context}}, {w, _value_meta, other}, default),
    do: ok(ok, same(v, w, same(context, other, atom(v, atom(context, plain(v, default))))))

  defp found(_pattern, _value, _default), do: :error

  defp ok({:__block__, _meta, [:ok]}, found), do: found
  defp ok(:ok, found), do: found
  defp ok(_atom, _found), do: :error

  defp missing({:__block__, _meta, [:error]}, found), do: found
  defp missing(:error, found), do: found
  defp missing(_pattern, _found), do: :error

  # Decided in the body, as Lean takes a repeated variable in a pattern
  # apart no better than a guard.
  defp same(a, b, found) do
    case a === b do
      true -> found
      false -> :error
    end
  end

  defp atom(a, found) do
    case is_atom(a) do
      true -> found
      false -> :error
    end
  end

  defp literal({:__block__, _meta, [value]}, found), do: literal(value, found)
  defp literal({:%{}, _meta, []}, found), do: found
  defp literal([], found), do: found

  defp literal(value, found) when is_atom(value) or is_number(value) or is_binary(value),
    do: found

  defp literal(_value, _found), do: :error

  # `Enum.reduce(xs, [], f)`, nested or piped, and the parts to build
  # `Enum.map/2` from.
  defp reduced(
         {{:., dot, [{:__aliases__, _alias, [:Enum]} = enum, :reduce]}, meta, [xs, empty, f]}
       ),
       do: empty_list(empty, {:call, {:., dot, [enum, :map]}, meta, xs, f})

  defp reduced(
         {:|>, pipe,
          [xs, {{:., dot, [{:__aliases__, _alias, [:Enum]} = enum, :reduce]}, meta, [empty, f]}]}
       ),
       do: empty_list(empty, {:pipe, {:., dot, [enum, :map]}, meta, xs, f, pipe})

  defp reduced(_code), do: :error

  defp empty_list({:__block__, _meta, [[]]}, found), do: found
  defp empty_list([], found), do: found
  defp empty_list(_code, _found), do: :error

  defp reversed({:call, map, meta, xs, f}, code),
    do: stepped(stepper(f), map, meta, xs, nil, code)

  defp reversed({:pipe, map, meta, xs, f, pipe}, code),
    do: stepped(stepper(f), map, meta, xs, pipe, code)

  defp reversed(_error, code), do: code

  # What each step conses: on every path (`Enum.map/2`), or on one
  # branch of an `if` whose other gives back the accumulator (`for`
  # with a filter, negated where the accumulator comes first).
  defp stepped({:map, x, fm, am, body}, map, meta, xs, nil, _code),
    do: {map, meta, [xs, {:fn, fm, [{:->, am, [[x], body]}]}]}

  defp stepped({:map, x, fm, am, body}, map, meta, xs, pipe, _code),
    do: {:|>, pipe, [xs, {map, meta, [{:fn, fm, [{:->, am, [[x], body]}]}]}]}

  defp stepped({:keep, x, c, e}, _map, meta, xs, _pipe, _code),
    do: {:for, line(meta), [{:<-, [], [x, xs]}, at_line(c, meta), [do: e]]}

  defp stepped({:drop, x, c, e}, _map, meta, xs, _pipe, _code),
    do: {:for, line(meta), [{:<-, [], [x, xs]}, {:!, line(meta), [at_line(c, meta)]}, [do: e]]}

  defp stepped(_error, _map, _meta, _xs, _pipe, code), do: code

  # Only the line, so that comments stay where they were and the `for`
  # prints as one written afresh would.
  defp line(meta), do: Keyword.take(meta, [:line])

  # The filter moves up from the step's `if` to the `for`'s line: on the
  # line it had, Elixir's printer would start it on a line of its own.
  defp at_line({form, filter_meta, args}, meta) when is_list(filter_meta),
    do: {form, Keyword.merge(filter_meta, line(meta)), args}

  defp at_line(filter, _meta), do: filter

  # `fn x, acc -> body end` of one clause, two distinct variables and a
  # body that reads `acc` only as the tail it conses onto.
  defp stepper(
         {:fn, fm,
          [{:->, am, [[{x, _x_meta, x_context} = xv, {acc, _acc_meta, acc_context}], body]}]}
       ) do
    case variable?(x, x_context) and variable?(acc, acc_context) and x !== acc do
      true -> step(steps(body, acc), filters(body, acc), xv, fm, am)
      false -> :error
    end
  end

  defp stepper(_f), do: :error

  defp step({:ok, body}, _filter, x, fm, am), do: {:map, x, fm, am, body}
  defp step(_error, {:keep, c, e}, x, _fm, _am), do: {:keep, x, c, e}
  defp step(_error, {:drop, c, e}, x, _fm, _am), do: {:drop, x, c, e}
  defp step(_error, _filter, _x, _fm, _am), do: :error

  # The body with each `[e | acc]` it returns as `e`, if every path
  # through its `if`s returns one.
  defp steps({:if, meta, [c, [{do_key, t}, {else_key, e}]]}, acc) do
    case {free?(c, acc), do_key(do_key, else_key(else_key, :ok)), steps(t, acc), steps(e, acc)} do
      {true, :ok, {:ok, t}, {:ok, e}} -> {:ok, {:if, meta, [c, [{do_key, t}, {else_key, e}]]}}
      _other -> :error
    end
  end

  defp steps(body, acc), do: consed(body, acc)

  defp consed({:__block__, _meta, [[{:|, _cons, [e, tail]}]]}, acc), do: cons(e, tail, acc)
  defp consed([{:|, _cons, [e, tail]}], acc), do: cons(e, tail, acc)
  defp consed(_body, _acc), do: :error

  defp cons(e, tail, acc) do
    case {free?(e, acc), accumulator?(tail, acc)} do
      {true, true} -> {:ok, e}
      _other -> :error
    end
  end

  defp accumulator?({name, _meta, context}, acc), do: name === acc and is_atom(context)
  defp accumulator?(_code, _acc), do: false

  # `if c, do: [e | acc], else: acc` and the other way round.
  defp filters({:if, _meta, [c, [{do_key, t}, {else_key, e}]]}, acc) do
    case {free?(c, acc), do_key(do_key, else_key(else_key, :ok)), consed(t, acc), consed(e, acc),
          accumulator?(t, acc), accumulator?(e, acc)} do
      {true, :ok, {:ok, x}, _e, _t_acc, true} -> {:keep, c, x}
      {true, :ok, _t, {:ok, x}, true, _e_acc} -> {:drop, c, x}
      _other -> :error
    end
  end

  defp filters(_body, _acc), do: :error

  defp else_key({:__block__, _meta, [:else]}, found), do: found
  defp else_key(:else, found), do: found
  defp else_key(_key, _found), do: :error

  # Whether `code` never names `acc`, nor reads every variable with
  # `binding/0` or names one a macro's caller bound with `var!/1`.
  defp free?({name, _meta, args}, acc),
    do:
      name !== acc and name !== :binding and name !== :var! and free?(name, acc) and
        free?(args, acc)

  defp free?({a, b}, acc), do: free?(a, acc) and free?(b, acc)
  defp free?([head | tail], acc), do: free?(head, acc) and free?(tail, acc)
  defp free?(_leaf, _acc), do: true

  # `fn x, acc -> Map.update(acc, key, 1, &(&1 + 1)) end`, its key
  # free of `acc`: `:self` where the key is `x` itself.
  defp counter(
         {:fn, fm,
          [
            {:->, am,
             [
               [{x, _x_meta, x_context} = xv, {acc, _acc_meta, acc_context}],
               {{:., _dot, [{:__aliases__, _alias, [:Map]}, :update]}, _meta,
                [map, key, one, increment]}
             ]}
          ]}
       ) do
    case variable?(x, x_context) and variable?(acc, acc_context) and x !== acc and
           accumulator?(map, acc) and free?(key, acc) and one?(one) and
           increment?(increment) do
      true -> keyed(xv, key, fm, am)
      false -> :error
    end
  end

  defp counter(_f), do: :error

  defp keyed({x, _meta, context} = xv, {y, _key_meta, other} = key, fm, am) do
    case x === y and context === other do
      true -> :self
      false -> {:by, {:fn, fm, [{:->, am, [[xv], key]}]}}
    end
  end

  defp keyed(xv, key, fm, am), do: {:by, {:fn, fm, [{:->, am, [[xv], key]}]}}

  defp one({:__block__, _meta, [1]}), do: true
  defp one(1), do: true
  defp one(_code), do: false

  defp one?(code), do: one(code)

  # `&(&1 + 1)` or `fn n -> n + 1 end`, which add one to the count.
  defp increment?({:&, _meta, [{:+, _plus, [{:&, _hole, [1]}, one]}]}), do: one(one)

  defp increment?(
         {:fn, _meta,
          [{:->, _arrow, [[{n, _n_meta, context}], {:+, _plus, [{m, _m_meta, other}, one]}]}]}
       ),
       do: n === m and context === other and variable?(n, context) and one(one)

  defp increment?(_code), do: false

  defp counted(:self, dot, enum, meta, xs, nil, _code),
    do: {{:., dot, [enum, :frequencies]}, meta, [xs]}

  defp counted(:self, dot, enum, meta, xs, pipe, _code),
    do: {:|>, pipe, [xs, {{:., dot, [enum, :frequencies]}, meta, []}]}

  defp counted({:by, f}, dot, enum, meta, xs, nil, _code),
    do: {{:., dot, [enum, :frequencies_by]}, meta, [xs, f]}

  defp counted({:by, f}, dot, enum, meta, xs, pipe, _code),
    do: {:|>, pipe, [xs, {{:., dot, [enum, :frequencies_by]}, meta, [f]}]}

  defp counted(_error, _dot, _enum, _meta, _xs, _pipe, code), do: code

  # `fn pattern, acc -> Map.update(acc, key, [value], &(&1 ++ [value])) end`,
  # its key and value variables of the pattern, which binds each name once
  # and nothing named `acc`.
  defp appender(
         {:fn, fm,
          [
            {:->, am,
             [
               [pattern, {acc, _acc_meta, acc_context}],
               {{:., _dot, [{:__aliases__, _alias, [:Map]}, :update]}, _meta,
                [map, key, single, append]}
             ]}
          ]}
       ) do
    names = bound(pattern, [])

    case variable?(acc, acc_context) and is_list(names) and
           not member?(acc, names) and accumulator?(map, acc) and named?(key, names) and
           single?(single, append) and named?(single_value(single), names) do
      true -> by_key(pattern, key, single_value(single), fm, am)
      false -> :error
    end
  end

  defp appender(_f), do: :error

  # The names a pattern binds, or `:error` for a name bound twice or a
  # pattern other than variables, literals, tuples and lists.
  defp bound(_names, :error), do: :error

  defp bound({:_, _meta, context}, names) when is_atom(context), do: names

  defp bound({name, _meta, context}, names) when is_atom(name) and is_atom(context) do
    case variable?(name, context) and not member?(name, names) do
      true -> [name | names]
      false -> :error
    end
  end

  defp bound({:__block__, _meta, [inner]}, names), do: bound(inner, names)
  defp bound({:{}, _meta, elements}, names), do: bound(elements, names)
  defp bound({:|, _meta, [head, tail]}, names), do: bound(tail, bound(head, names))
  defp bound({left, right}, names), do: bound(right, bound(left, names))
  defp bound([], names), do: names
  defp bound([head | tail], names), do: bound(tail, bound(head, names))

  defp bound(literal, names) when is_atom(literal) or is_number(literal) or is_binary(literal),
    do: names

  defp bound(_pattern, _names), do: :error

  defp member?(_name, []), do: false
  defp member?(name, [other | rest]), do: name === other or member?(name, rest)

  defp named?({name, _meta, context}, names) when is_atom(name) and is_atom(context),
    do: name !== :_ and member?(name, names)

  defp named?(_code, _names), do: false

  # `[value]` and `&(&1 ++ [value])` or `fn list -> list ++ [value] end`.
  defp single?(single, append), do: singleton(single, append)

  defp singleton({:__block__, _meta, [[value]]}, append), do: appends?(append, value)
  defp singleton([value], append), do: appends?(append, value)
  defp singleton(_single, _append), do: false

  defp single_value({:__block__, _meta, [[value]]}), do: value
  defp single_value([value]), do: value

  defp appends?({:&, _meta, [{:++, _plus, [{:&, _hole, [1]}, single]}]}, value),
    do: same_single?(single, value)

  defp appends?(
         {:fn, _meta,
          [
            {:->, _arrow,
             [
               [{list, _list_meta, context}],
               {:++, _plus, [{other, _other_meta, other_context}, single]}
             ]}
          ]},
         value
       ),
       do:
         variable?(list, context) and list === other and context === other_context and
           same_single?(single, value)

  defp appends?(_append, _value), do: false

  defp same_single?({:__block__, _meta, [[element]]}, value), do: same_variable?(element, value)
  defp same_single?([element], value), do: same_variable?(element, value)
  defp same_single?(_single, _value), do: false

  defp same_variable?({name, _meta, context}, {other, _other_meta, other_context}),
    do: name === other and context === other_context

  defp same_variable?(_code, _value), do: false

  # The key and value functions: the pattern with every other variable
  # written `_`. An element that is itself the value needs no function.
  defp by_key(pattern, key, value, fm, am) do
    key_fun = {:fn, line(fm), [{:->, line(am), [[blank(pattern, key)], key]}]}

    case same_variable?(pattern, value) do
      true ->
        {:by, key_fun, nil}

      false ->
        {:by, key_fun, {:fn, line(fm), [{:->, line(am), [[blank(pattern, value)], value]}]}}
    end
  end

  defp blank({:_, _meta, _context} = wild, _kept), do: wild

  defp blank({name, meta, context} = variable, kept) when is_atom(name) and is_atom(context) do
    case same_variable?(variable, kept) do
      true -> variable
      false -> {:_, meta, nil}
    end
  end

  defp blank({:__block__, meta, [inner]}, kept), do: {:__block__, meta, [blank(inner, kept)]}
  defp blank({:{}, meta, elements}, kept), do: {:{}, meta, blank(elements, kept)}

  defp blank({:|, meta, [head, tail]}, kept),
    do: {:|, meta, [blank(head, kept), blank(tail, kept)]}

  defp blank({left, right}, kept), do: {blank(left, kept), blank(right, kept)}
  defp blank([head | tail], kept), do: [blank(head, kept) | blank(tail, kept)]
  defp blank(literal, _kept), do: literal

  defp grouping({:by, key, nil}, dot, enum, meta, xs, nil, _code),
    do: {{:., dot, [enum, :group_by]}, meta, [xs, key]}

  defp grouping({:by, key, nil}, dot, enum, meta, xs, pipe, _code),
    do: {:|>, pipe, [xs, {{:., dot, [enum, :group_by]}, meta, [key]}]}

  defp grouping({:by, key, value}, dot, enum, meta, xs, nil, _code),
    do: {{:., dot, [enum, :group_by]}, meta, [xs, key, value]}

  defp grouping({:by, key, value}, dot, enum, meta, xs, pipe, _code),
    do: {:|>, pipe, [xs, {{:., dot, [enum, :group_by]}, meta, [key, value]}]}

  defp grouping(_error, _dot, _enum, _meta, _xs, _pipe, code), do: code

  defp map_new(dot, alias_meta), do: {:., dot, [{:__aliases__, alias_meta, [:Map]}, :new]}

  defp empty_map({:%{}, _meta, []}, found), do: found
  defp empty_map(_code, _found), do: :error

  # A capture's arity is its highest placeholder, and a capture within a
  # capture does not compile, so every placeholder in the body is the
  # capture's own. `&name/1` must capture a name, as `&((&1 + &2) / 1)`
  # divides and takes two arguments.
  defp unary({:fn, _meta, [_ | _] = clauses}, found), do: clauses(clauses, found)

  defp unary({:&, _meta, [{:/, _slash, [name, arity]}]}, found),
    do: named(name, one(arity, found))

  defp unary({:&, _meta, [body]}, found), do: first_only(holes(body, :none), found)
  defp unary(_f, _found), do: :error

  defp first_only(:first, found), do: found
  defp first_only(_holes, _found), do: :error

  # `:none`, `:first` for `&1` alone, or `:other`.
  defp holes({:&, _meta, [1]}, :none), do: :first
  defp holes({:&, _meta, [1]}, holes), do: holes
  defp holes({:&, _meta, [_n]}, _holes), do: :other
  defp holes({form, _meta, args}, holes), do: holes(args, holes(form, holes))
  defp holes({a, b}, holes), do: holes(b, holes(a, holes))
  defp holes([head | tail], holes), do: holes(tail, holes(head, holes))
  defp holes(_code, holes), do: holes

  # A `when` with more than one argument before it takes them all.
  defp clauses([{:->, _meta, [[{:when, _when, [_arg, _guard]}], _body]} | rest], found),
    do: clauses(rest, found)

  defp clauses([{:->, _meta, [[{:when, _when, _args}], _body]} | _rest], _found), do: :error
  defp clauses([{:->, _meta, [[_arg], _body]} | rest], found), do: clauses(rest, found)
  defp clauses([], found), do: found
  defp clauses(_clauses, _found), do: :error

  # The remote forms come first, as a local name's pattern matches them
  # too.
  defp named({{:., _dot, [{:__aliases__, _alias, _parts}, name]}, _meta, []}, found),
    do: atoms(name, :name, found)

  # An atom the formatter wrapped keeps its value in the block.
  defp named({{:., _dot, [{:__block__, _block, [module]}, name]}, _meta, []}, found),
    do: atoms(module, name, found)

  defp named({{:., _dot, [module, name]}, _meta, []}, found), do: atoms(module, name, found)
  defp named({name, _meta, context}, found), do: atoms(name, context, found)
  defp named(_name, _found), do: :error

  defp atoms(a, b, found) when is_atom(a) and is_atom(b), do: found
  defp atoms(_a, _b, _found), do: :error

  defp one({:__block__, _meta, [1]}, found), do: found
  defp one(1, found), do: found
  defp one(_arity, _found), do: :error
end
