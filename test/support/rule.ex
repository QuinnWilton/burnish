defmodule Burnish.Test.Rule do
  @moduledoc """
  Rules stated for the laws: `rule name(x), lhs, rhs` defines `name_lhs/1`
  and `name_rhs/1`, the code the rule matches and the code it writes, and
  `name?/1`, whether both give the same outcome for `x`: the same value,
  or the same exception. Plain functions, so the laws over them are pure.
  """

  @doc "Defines a rule's two sides and their comparison."
  defmacro rule({name, _, [arg]}, lhs, rhs) do
    # A side need not read every variable of the pattern.
    arg =
      Macro.prewalk(
        arg,
        &Macro.update_meta(&1, fn meta -> Keyword.put(meta, :generated, true) end)
      )

    lhs_name = :"#{name}_lhs"
    rhs_name = :"#{name}_rhs"

    quote do
      @doc false
      def unquote(lhs_name)(unquote(arg)), do: unquote(lhs)

      @doc false
      def unquote(rhs_name)(unquote(arg)), do: unquote(rhs)

      @doc false
      def unquote(:"#{name}?")(arg) do
        left =
          try do
            {:ok, unquote(lhs_name)(arg)}
          catch
            kind, reason -> {kind, reason}
          end

        right =
          try do
            {:ok, unquote(rhs_name)(arg)}
          catch
            kind, reason -> {kind, reason}
          end

        left === right
      end
    end
  end
end
