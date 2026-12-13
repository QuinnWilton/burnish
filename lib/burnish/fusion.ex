defmodule Burnish.Fusion do
  @moduledoc """
  Pipelines that a standard function's own definition writes as one call.

  `Map.new(xs, f)` is defined, for anything but a map, as
  `:maps.from_list(Enum.map(xs, f))`, and `Map.new/1` and
  `Enum.into(list, %{})` of the list `Enum.map/2` returns as
  `:maps.from_list(list)`. So `xs |> Enum.map(f) |> Map.new()` and
  `Enum.into(Enum.map(xs, f), %{})` run the same code as `Map.new(xs,
  f)`, whatever `xs` is and whatever `f` does: the one call to
  `Enum.map(xs, f)` on each side, then the same map built from its
  result. On a map, `Map.new/2` walks it with `:maps.iterator/1`, which
  visits its pairs in the order `:maps.to_list/1`, which `Enum.map/2`
  enumerates, gives. That is proved from the modules' own code
  (`test/laws/fusion_test.exs`).

  `Map.new/2` requires a function of one argument, even of an empty
  `xs`, where `Enum.map/2` calls nothing, so `f` must be one by its
  syntax: an anonymous function whose clauses each take one argument, a
  capture of a named function of arity one, or a capture whose only
  placeholder is `&1`. The modules must be named
  as written, `Map` and `Enum` for Elixir's; that the file aliases no
  other module to either name is a claim `Burnish.Formatter` keeps.

  `fuse/2` takes the relation the rewrite keeps. Under `:same`, the one
  `Burnish.Lower` keeps, it is `fuse/1`. Under `:raises` it also writes
  `xs |> Enum.map(f) |> Enum.join(joiner)` as `xs |> Enum.map_join(joiner,
  f)`, which returns what the pipeline returns and raises whenever it
  raises, but not always the same exception, nor after the same calls:
  the pipeline calls `f` on every element before it turns any result into
  a string, and `Enum.map_join/3` turns each result into a string as `f`
  returns it, so a result `String.Chars` does not take raises there
  before `f` sees the next element. The joiner must be a literal string,
  as the pipeline evaluates it after calling `f` and `Enum.map_join/3`
  before.

  Written as plain clauses and recursion, without `Enum`, so that Lynx
  translates it: `Burnish.Lower` lowers every call through `fuse/1`.
  """

  @typedoc """
  What a rewrite keeps: `:same` keeps every value, exception and call;
  `:raises` keeps every value and whether the code raises, not which
  exception it raises nor what it calls before it does.
  """
  @type relation() :: :same | :raises

  @doc "The modules whose calls `fuse/1` reads and writes."
  @spec modules() :: [atom()]
  def modules, do: [:Enum, :Map]

  @doc """
  `code` as one call of `Map.new/2`, if it builds a map from what
  `Enum.map/2` returns with `Map.new/1` or `Enum.into(_, %{})`, nested
  or piped; `code` itself otherwise. A pipeline that starts from `xs`
  keeps its pipe: `xs |> Enum.map(f) |> Map.new()` becomes
  `xs |> Map.new(f)`.
  """
  @spec fuse(Macro.t()) :: Macro.t()
  def fuse({{:., _dot, [{:__aliases__, _alias, [:Map]}, :new]} = new, meta, [mapped]} = code),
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
         [mapped, {{:., dot, [{:__aliases__, alias_meta, [:Enum]}, :into]}, meta, [empty]}]} =
          code
      ),
      do: piped(empty_map(empty, mapped(mapped)), map_new(dot, alias_meta), pipe, meta, code)

  def fuse(code), do: code

  @doc """
  `code` as `fuse/1` writes it, and under `:raises` a string joined from
  what `Enum.map/2` returns as one call of `Enum.map_join/3`, nested or
  piped, with a literal string or no joiner.
  """
  @spec fuse(Macro.t(), relation()) :: Macro.t()
  def fuse(code, :same), do: fuse(code)
  def fuse(code, :raises), do: join(fuse(code))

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

  # The joiner on the line of the `Enum.map/2` call it now comes before:
  # Elixir's printer puts a call's arguments one per line where one is
  # on a later line than the next, as the joiner of a pipeline over two
  # lines is.
  defp moved([{:__block__, meta, [string]}], mapped),
    do: [{:__block__, Keyword.put(meta, :line, map_line(mapped, meta[:line])), [string]}]

  defp moved(joiner, _mapped), do: joiner

  defp map_line({{:., _dot, [_enum, :map]}, meta, _args}, line),
    do: Keyword.get(meta, :line, line)

  defp map_line({:|>, _pipe, [_xs, mapped]}, line), do: map_line(mapped, line)
  defp map_line(_mapped, line), do: line

  # No joiner, or a literal string: one with interpolation runs code,
  # which the pipeline runs after `f` and `Enum.map_join/3` before.
  defp joiner([], found), do: found
  defp joiner([{:__block__, _meta, [string]}], found) when is_binary(string), do: found
  defp joiner([string], found) when is_binary(string), do: found
  defp joiner(_joiner, _found), do: :error

  # Each helper below returns what it is given to pass on (`found`) or
  # `:error`, deciding by patterns, so that the proof that `fuse/1`
  # returns follows each clause without splitting on a boolean.

  # `Enum.map(xs, f)` as `{:call, xs, f}`, `xs |> Enum.map(f)` as
  # `{:pipe, xs, f}`, for an `f` of one argument by its syntax.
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

  defp map_new(dot, alias_meta), do: {:., dot, [{:__aliases__, alias_meta, [:Map]}, :new]}

  defp empty_map({:%{}, _meta, []}, found), do: found
  defp empty_map(_code, _found), do: :error

  # An anonymous function whose every clause takes one argument, guarded
  # or not, a capture of a named function of arity one, or a capture
  # whose body holds `&1` and no other placeholder: a function of arity
  # one whatever it does. A capture's arity is its highest placeholder,
  # and a capture within a capture does not compile, so every
  # placeholder in the body is the capture's own. A capture of a name
  # must be of a name, as `&((&1 + &2) / 1)` divides and takes two
  # arguments.
  defp unary({:fn, _meta, [_ | _] = clauses}, found), do: clauses(clauses, found)

  defp unary({:&, _meta, [{:/, _slash, [name, arity]}]}, found),
    do: named(name, one(arity, found))

  defp unary({:&, _meta, [body]}, found), do: first_only(holes(body, :none), found)
  defp unary(_f, _found), do: :error

  defp first_only(:first, found), do: found
  defp first_only(_holes, _found), do: :error

  # The placeholders `code` holds, from those found before it (`holes`):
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

  # A remote function's name, by an alias or an atom, or a local one's;
  # the remote forms first, as a local name's pattern matches them too.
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
