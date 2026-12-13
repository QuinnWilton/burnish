# A deeper property run (`BURNISH_RUNS`) takes as long as it needs:
# ExUnit's per-test limit is set for the default number of cases.
case System.get_env("BURNISH_RUNS") do
  nil -> ExUnit.start()
  _runs -> ExUnit.start(timeout: :infinity)
end
