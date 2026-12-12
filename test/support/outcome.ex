defmodule Burnish.Test.Outcome do
  @moduledoc false

  alias Burnish.Core

  # What evaluating `expr` gives, and the state after it: its value or
  # what it raises, and the calls it made. Laws compare outcomes, so a
  # rewrite that changes which exception an expression raises, or which
  # calls it makes, is caught as surely as one that changes its value.
  # Evaluation raises only on a term that is no expression, which the
  # laws, quantifying over every term, meet too.
  @spec outcome(Core.t(), Core.env(), Core.state()) :: {Core.result(), Core.state()} | tuple()
  def outcome(expr, env, state \\ {%{}, []}) do
    Core.eval(expr, env, state)
  catch
    kind, reason -> {:not_an_expression, kind, reason}
  end
end
