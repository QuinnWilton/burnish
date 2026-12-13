defmodule Burnish.Test.Runs do
  @moduledoc false

  # How many cases a property checks: `default`, or `BURNISH_RUNS` where
  # it is set, so that a deeper run needs no edit to the tests (an edit
  # that a `mix test` started meanwhile would run, and time out on).
  @spec runs(pos_integer()) :: pos_integer()
  def runs(default) do
    case System.get_env("BURNISH_RUNS") do
      nil -> default
      runs -> parse(runs)
    end
  end

  defp parse(runs) do
    case Integer.parse(runs) do
      {n, ""} when n > 0 ->
        n

      _other ->
        raise ArgumentError,
              "BURNISH_RUNS must be a positive integer, the cases each property checks, got: #{inspect(runs)}"
    end
  end
end
