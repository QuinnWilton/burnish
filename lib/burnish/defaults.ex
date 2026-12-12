defmodule Burnish.Defaults do
  @moduledoc """
  Calls that pass a standard function's default argument explicitly.

  A function declared with a default, `def get(map, key, default \\\\
  nil)`, is compiled as two: `get/3`, and `get/2`, whose one clause
  calls `get/3` with `nil`. So `Map.get(m, k, nil)` and `Map.get(m, k)`
  run the same code, whatever `m` and `k` are and whatever the call
  does, and `drop/1` writes the first as the second. That each entry's
  shorter function is such a call, with that default, is proved from
  the module's own code (`test/laws/defaults_test.exs`), and the law
  file does not compile unless its laws name exactly `defaults/0`.

  The default must be written as the literal itself, so that leaving it
  out evaluates nothing less: a literal does nothing when evaluated. The
  module must be named as written, `Map` for Elixir's; that the file
  aliases no other module to the name is a claim `Burnish.Formatter`
  keeps.

  Written as plain clauses and recursion, without `Enum`, so that Lynx
  translates it: `Burnish.Lower` lowers every call through `drop/1`.
  """

  @typedoc "A function by module alias, name and arity, the place of its default, and the default."
  @type entry() :: {atom(), atom(), pos_integer(), non_neg_integer(), term()}

  # The default is never the first argument, so a pipe never supplies it.
  # Defaults that say something the reader would otherwise look up, a
  # unit (`:second`) or a timeout (`5000`), are left as written.
  @defaults [
    {:Access, :key, 2, 1, nil},
    {:Application, :get_env, 3, 2, nil},
    {:Enum, :at, 3, 2, nil},
    {:Enum, :chunk_every, 4, 3, []},
    {:Enum, :find, 3, 1, nil},
    {:Enum, :join, 2, 1, ""},
    {:Enum, :map_join, 3, 1, ""},
    {:Enum, :sort_by, 3, 2, :asc},
    {:Enum, :with_index, 2, 1, 0},
    {:Exception, :format, 3, 2, []},
    {:Exception, :format_banner, 3, 2, []},
    {:Exception, :normalize, 3, 2, []},
    {:File, :open, 2, 1, []},
    {:Float, :ceil, 2, 1, 0},
    {:Float, :floor, 2, 1, 0},
    {:Float, :round, 2, 1, 0},
    {:Integer, :parse, 2, 1, 10},
    {:Keyword, :get, 3, 2, nil},
    {:Keyword, :pop, 3, 2, nil},
    {:List, :first, 2, 1, nil},
    {:List, :keysort, 3, 2, :asc},
    {:Map, :get, 3, 2, nil},
    {:Map, :pop, 3, 2, nil},
    {:Module, :get_attribute, 3, 2, nil},
    {:OptionParser, :next, 2, 1, []},
    {:OptionParser, :parse, 2, 1, []},
    {:Process, :get, 2, 1, nil},
    {:Stream, :chunk_every, 4, 3, []},
    {:System, :get_env, 2, 1, nil}
  ]

  @doc "The functions whose default `drop/1` leaves out."
  @spec defaults() :: [entry()]
  def defaults, do: @defaults

  @doc """
  `code` without the default argument it passes explicitly, if it calls
  a function of `defaults/0` with that default written literally,
  directly or as the right side of a pipe; `code` itself otherwise.
  """
  @spec drop(Macro.t()) :: Macro.t()
  def drop({{:., _dot, [{:__aliases__, _alias, [module]}, name]} = callee, meta, args} = code) do
    case dropped(module, name, args, 0) do
      {:ok, args} -> {callee, meta, args}
      :error -> code
    end
  end

  def drop(
        {:|>, pipe,
         [subject, {{:., _dot, [{:__aliases__, _alias, [module]}, name]} = callee, meta, args}]} =
          code
      ) do
    case dropped(module, name, args, 1) do
      {:ok, args} -> {:|>, pipe, [subject, {callee, meta, args}]}
      :error -> code
    end
  end

  def drop(code), do: code

  # `args`, the arguments written after the `offset` a pipe supplies,
  # without the default, if they pass it in its place.
  defp dropped(module, name, args, offset) do
    case entry(module, name, count(args, offset)) do
      {:ok, index, default} -> cut(args, index - offset, default)
      :error -> :error
    end
  end

  for {module, name, arity, index, default} <- @defaults do
    defp entry(unquote(module), unquote(name), unquote(arity)),
      do: {:ok, unquote(index), unquote(default)}
  end

  defp entry(_module, _name, _arity), do: :error

  # The length of `args` plus `n`: any term is counted, a proper list or
  # not, so that `drop/1` returns whatever it is given.
  defp count([_arg | rest], n), do: count(rest, n + 1)
  defp count(_args, n), do: n

  # `args` without its `index`th, if that is `default` written literally.
  defp cut([arg | rest], 0, default) do
    case default?(arg, default) do
      true -> {:ok, rest}
      false -> :error
    end
  end

  defp cut([arg | rest], index, default) do
    case cut(rest, index - 1, default) do
      {:ok, rest} -> {:ok, [arg | rest]}
      :error -> :error
    end
  end

  defp cut(_args, _index, _default), do: :error

  # A literal the formatter wrapped keeps its value in the block.
  defp default?({:__block__, _meta, [value]}, default), do: value === default
  defp default?(value, default), do: value === default
end
