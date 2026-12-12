defmodule Burnish.MixProject do
  use Mix.Project

  @version "0.1.0"
  @source_url "https://github.com/QuinnWilton/burnish"

  def project do
    [
      app: :burnish,
      version: @version,
      elixir: "~> 1.20",
      start_permanent: Mix.env() == :prod,
      deps: deps() ++ laws_deps(),
      elixirc_paths: elixirc_paths(Mix.env()),
      # The laws load only where Lynx is a dependency (`laws_deps/0`).
      test_load_filters: [&(String.ends_with?(&1, "_test.exs") and not laws_without_lynx?(&1))],
      test_ignore_filters: [&laws_without_lynx?/1],
      # The laws build their own tree, so the plain suite never starts Lynx.
      build_path: if(laws_deps() == [], do: "_build", else: "_build/laws"),
      dialyzer: [
        plt_add_apps: [:ex_unit, :mix],
        plt_local_path: "priv/plts/project.plt",
        plt_core_path: "priv/plts/core.plt"
      ],

      # Hex
      description:
        "A mix format plugin that simplifies Elixir by equality saturation, " <>
          "with every rewrite proved in Lean",
      package: package(),
      docs: docs(),
      source_url: @source_url,
      homepage_url: @source_url
    ]
  end

  def application do
    [
      extra_applications: [:logger]
    ]
  end

  defp elixirc_paths(:test), do: ["lib", "test/support"]
  defp elixirc_paths(_), do: ["lib"]

  defp deps do
    [
      {:credo, "~> 1.7", only: [:dev, :test], runtime: false},
      {:dialyxir, "~> 1.4", only: [:dev, :test], runtime: false},
      {:ex_doc, "~> 0.35", only: :dev, runtime: false},
      {:stream_data, "~> 1.0", only: [:dev, :test]}
    ]
  end

  # Laws proved in Lean (`test/laws`). Lynx builds its Lean library when it
  # compiles, which takes Lean's toolchain and minutes, so it is a
  # dependency only where the laws run: `BURNISH_LAWS=1 mix test --only laws`.
  defp laws_without_lynx?(path),
    do: String.starts_with?(path, "test/laws/") and laws_deps() == []

  defp laws_deps do
    case System.get_env("BURNISH_LAWS") do
      nil ->
        []

      _ ->
        [
          # upstream: {:lynx, github: "josevalim/lynx", ref: "fc77a1e01ff6b2d2d3083dc29565ba83684805c0", only: :test}
          {:lynx,
           github: "quinnwilton/lynx",
           branch: "fix/beam-box/import-options",
           only: :test,
           override: true}
        ]
    end
  end

  defp package do
    [
      licenses: ["MIT"],
      links: %{"GitHub" => @source_url},
      files: ~w(lib mix.exs README.md LICENSE CHANGELOG.md .formatter.exs)
    ]
  end

  defp docs do
    [
      main: "Burnish",
      source_ref: "v#{@version}",
      source_url: @source_url
    ]
  end
end
