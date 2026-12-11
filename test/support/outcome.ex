defmodule Burnish.Test.Outcome do
  @moduledoc false

  alias Burnish.Core

  # What evaluating `expr` gives: its value, or the exception it raises.
  # Laws compare outcomes, so a rewrite that changes which exception an
  # expression raises is caught as surely as one that changes its value.
  @spec outcome(Core.t(), Core.env()) :: {:ok, term()} | {atom(), term()}
  def outcome(expr, env) do
    {:ok, Core.eval(expr, env)}
  catch
    kind, reason -> {kind, reason}
  end
end
