defmodule Burnish.Test.World do
  @moduledoc false

  # The world a real run's calls see, for the differential test. The core
  # answers a call by its code, the variables it reads and the calls made
  # before it (`Burnish.Core.eval/3`); `call/2` answers by the same key,
  # from an oracle seeded per run, and records each answer, so the run
  # gives the world the core is then evaluated in.

  @doc "Starts a run whose calls are the codes `codes` names by id."
  @spec start(%{non_neg_integer() => Macro.t()}, integer()) :: :ok
  def start(codes, seed) do
    Process.put(__MODULE__, %{codes: codes, seed: seed, log: [], answers: %{}})
    :ok
  end

  @doc "The calls the run made, the latest first, and the answers they had."
  @spec finish() :: {[Macro.t()], map()}
  def finish do
    %{log: log, answers: answers} = Process.delete(__MODULE__)
    {log, answers}
  end

  @doc "The call with id `id`, reading the variables in `binding`."
  @spec call(non_neg_integer(), map()) :: term()
  def call(id, binding) do
    %{codes: codes, seed: seed, log: log, answers: answers} = run = Process.get(__MODULE__)
    code = Map.fetch!(codes, id)
    key = {code, binding, log}
    answer = oracle(key, seed)
    Process.put(__MODULE__, %{run | log: [code | log], answers: Map.put(answers, key, answer)})

    case answer do
      {:ok, value} -> value
      {:raise, :error, reason} -> :erlang.error(reason)
    end
  end

  defp oracle(key, seed) do
    case :erlang.phash2({key, seed}, 8) do
      0 -> {:raise, :error, :boom}
      n -> {:ok, Enum.at([0, 1, 2, true, false, nil, :a], n - 1)}
    end
  end
end
