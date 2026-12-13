defmodule Burnish.DefaultsLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @moduletag timeout: :infinity

  # `Burnish.Defaults.drop/1` writes `Map.get(m, k, nil)` as
  # `Map.get(m, k)`. The claim is an equation between functions, stated
  # in Lean (`test/laws/defaults`): the shorter function is the longer one
  # applied to the default. A law compares two runs, so it could not say
  # this where a run does not end. Lynx translates only what a law
  # reaches, so trivial laws reach every pair and the postlude proves the
  # equations.

  @postlude Path.expand("defaults/DefaultsLaws/Proofs.lean", __DIR__)
  @external_resource @postlude

  # One theorem per entry of `Burnish.Defaults.defaults/0`, named by
  # module and function (`map_get`), proved by rewriting with the shorter
  # function's definition: `rfl` proves any default where the longer
  # function is cut off, as a cutoff ignores its arguments.
  #
  # The equation's arguments are checked too: the longer function's are
  # the shorter's with the table's default, written in Lean, put at the
  # table's index (after the dispatcher, for a function that takes one).
  lean_default = fn
    nil -> "(.atom \"nil\")"
    [] -> ".nil"
    "" -> "empty"
    atom when is_atom(atom) -> "(.atom \"#{atom}\")"
    integer when is_integer(integer) -> "(.integer #{integer})"
  end

  arguments = fn text -> Regex.scan(~r/\([^()]*\)|\S+/, text) |> List.flatten() end

  for {module, name, arity, index, default} <- Burnish.Defaults.defaults() do
    theorem = "#{Macro.underscore(Atom.to_string(module))}_#{name}"
    short = "Elixir.#{module}.«#{name}/#{arity - 1}»"
    long = "Elixir.#{module}.«#{name}/#{arity}»"

    equation =
      ~r/theorem #{theorem}\b[^\n]*:\n\s*#{Regex.escape(short)} ([^=\n]*) = #{Regex.escape(long)} ([^\n]*) := by rw \[#{Regex.escape(short)}\]\n/

    with [_, short_args, long_args] <- Regex.run(equation, File.read!(@postlude)),
         short_args = arguments.(short_args),
         offset = if(List.first(short_args) == "d", do: 1, else: 0),
         true <-
           arguments.(long_args) ==
             List.insert_at(short_args, index + offset, lean_default.(default)) do
      :ok
    else
      _ ->
        raise "#{@postlude} states no equation #{theorem} that #{short} is #{long} with " <>
                "#{inspect(default)} at argument #{index}, proved by rewriting with #{short}"
    end
  end

  # Every pair the table names, called, so that the group translates it.
  @doc false
  def reached(a, b, f) do
    {Map.get(a, b), Map.get(a, b, nil), Map.pop(a, b), Map.pop(a, b, nil), Keyword.get(a, b),
     Keyword.get(a, b, nil), Keyword.pop(a, b), Keyword.pop(a, b, nil), List.first(a),
     List.first(a, nil), Process.get(a), Process.get(a, nil), Enum.at(a, b), Enum.at(a, b, nil),
     Enum.find(a, f), Enum.find(a, nil, f), Enum.join(a), Enum.join(a, ""), Enum.map_join(a, f),
     Enum.map_join(a, "", f), Enum.with_index(a), Enum.with_index(a, 0)}
  end

  @doc false
  def reached_more(a, b, c, f) do
    {Enum.chunk_every(a, b, c), Enum.chunk_every(a, b, c, []), Enum.sort_by(a, f),
     Enum.sort_by(a, f, :asc), Stream.chunk_every(a, b, c), Stream.chunk_every(a, b, c, [])}
  end

  # A variable per type the calls ask of it.
  @doc false
  def reached_typed(kind, payload, x, string, argv) do
    {Exception.format(kind, payload), Exception.format(kind, payload, []),
     Exception.normalize(kind, payload), Exception.normalize(kind, payload, []), Float.ceil(x),
     Float.ceil(x, 0), Float.floor(x), Float.floor(x, 0), Float.round(x), Float.round(x, 0),
     Integer.parse(string), Integer.parse(string, 10), OptionParser.next(argv),
     OptionParser.next(argv, []), OptionParser.parse(argv), OptionParser.parse(argv, [])}
  end

  # Functions that read the world: the application environment, the
  # operating system's, a file, a module being compiled.
  @doc false
  def reached_world(map, key, app, tuples, kind, payload, path, module) do
    {Access.key(key), Access.key(key, nil), Application.get_env(app, key),
     Application.get_env(app, key, nil), Exception.format_banner(kind, payload),
     Exception.format_banner(kind, payload, []), File.open(path), File.open(path, []),
     List.keysort(tuples, map), List.keysort(tuples, map, :asc),
     Module.get_attribute(module, key), Module.get_attribute(module, key, nil),
     System.get_env(path), System.get_env(path, nil)}
  end

  reached =
    __ENV__.file
    |> File.read!()
    |> Code.string_to_quoted!()
    |> Macro.prewalk([], fn
      {{:., _, [{:__aliases__, _, [module]}, name]}, _, args} = node, acc when is_list(args) ->
        {node, [{module, name, length(args)} | acc]}

      node, acc ->
        {node, acc}
    end)
    |> elem(1)

  for {module, name, arity, _index, _default} <- Burnish.Defaults.defaults(),
      n <- [arity - 1, arity],
      {module, name, n} not in reached do
    raise "reached/3 does not call #{module}.#{name}/#{n}"
  end

  laws "default arguments" do
    postlude "defaults"

    # Enumerating anything but a list, turning anything but a binary into
    # a string, and the messages of errors, are left out: the equations
    # do not look inside the functions they relate.
    cutoff_impls Enumerable, except: [List]
    cutoff_impls String.Chars, except: [BitString]
    cutoff &Kernel.inspect/1
    cutoff &Kernel.inspect/2
    cutoff IO
    cutoff Protocol.UndefinedError
    cutoff &Enum.take_every_list/3

    # The longer functions' bodies, which the equations do not reach.
    cutoff &Enum.chunk_every/4
    cutoff &Enum.sort_by/3
    cutoff &Exception.format/3
    cutoff &Exception.normalize/3
    cutoff &Float.ceil/2
    cutoff &Float.floor/2
    cutoff &Float.round/2
    cutoff &Integer.parse/2
    cutoff &OptionParser.next/2
    cutoff &OptionParser.parse/2
    cutoff &Stream.chunk_every/4
    cutoff &Access.key/2
    cutoff &Application.get_env/3
    cutoff &Exception.format_banner/3
    cutoff &File.open/2
    cutoff &List.keysort/3
    cutoff &Module.get_attribute/3
    cutoff &System.get_env/2

    law reaches(a, b, f),
      ensures: is_function(fn -> reached(a, b, f) end, 0),
      proof: ~LEAN"simp [«reaches:ensures/3», Erlang.erlang.«is_function/2»]"

    law reaches_more(a, b, c, f),
      ensures: is_function(fn -> reached_more(a, b, c, f) end, 0),
      proof: ~LEAN"simp [«reaches_more:ensures/4», Erlang.erlang.«is_function/2»]"

    law reaches_world(map, key, app, tuples, kind, payload, path, module),
      ensures:
        is_function(
          fn -> reached_world(map, key, app, tuples, kind, payload, path, module) end,
          0
        ),
      proof: ~LEAN"simp [«reaches_world:ensures/8», Erlang.erlang.«is_function/2»]"

    law reaches_typed(kind, payload, x, string, argv),
      ensures: is_function(fn -> reached_typed(kind, payload, x, string, argv) end, 0),
      proof: ~LEAN"simp [«reaches_typed:ensures/5», Erlang.erlang.«is_function/2»]"
  end
end
