defmodule Burnish.Rewrite do
  @moduledoc """
  The one path from an expression's AST, and the steps the engine found
  for it, to the AST the formatter prints.

  Everything that finds a rewrite is untrusted: the e-graph, extraction,
  and the reuse of the original's layout in `Burnish.Lower.raise_like/2`.
  What is trusted is a validator: `valid?/3` accepts a printed AST only
  if the checker replays the steps on the original's core term and the
  printed AST lowers to exactly the term the replay gives. So whatever
  the untrusted parts got wrong, an AST `valid?/3` accepts evaluates as
  the original does (`test/laws/check_test.exs`, `valid_sound`), and
  `rewrite/2` returns nothing `valid?/3` refuses (`rewrite_valid`).

  This is translation validation (Pnueli, Siegel and Singerman, 1998):
  rather than prove the translator correct, prove a checker of its
  output, and run the checker on every output.
  """

  alias Burnish.{Check, Lower}

  @doc """
  The AST to print for `ast` after `steps`, or `:error` if the steps do
  not replay on it or the AST raised from their result does not lower
  back to that result.
  """
  @spec rewrite(Macro.t(), term()) :: {:ok, Macro.t()} | :error
  def rewrite(ast, steps) do
    case Lower.lower(ast) do
      {:ok, core} ->
        case Check.check(core, steps) do
          {:ok, new} -> validated(ast, steps, Lower.raise_like(new, ast))
          _refused -> :error
        end

      _refused ->
        :error
    end
  end

  defp validated(ast, steps, printed) do
    case valid?(ast, steps, printed) do
      true -> {:ok, printed}
      _refused -> :error
    end
  end

  @doc """
  Whether `printed` may replace `ast`: `ast` lowers, the checker accepts
  `steps` on its core term, and `printed` lowers to the term that gives.
  """
  @spec valid?(Macro.t(), term(), Macro.t()) :: boolean()
  def valid?(ast, steps, printed) do
    case Lower.lower(ast) do
      {:ok, core} ->
        case Check.check(core, steps) do
          {:ok, new} -> lowers_to?(printed, new)
          _refused -> false
        end

      _refused ->
        false
    end
  end

  defp lowers_to?(printed, new) do
    case Lower.lower(printed) do
      {:ok, back} -> back === new
      _refused -> false
    end
  end
end
