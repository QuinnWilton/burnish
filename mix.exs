defmodule Burnish.MixProject do
  use Mix.Project

  @version "0.1.0"
  @source_url "https://github.com/QuinnWilton/burnish"

  def project do
    [
      app: :burnish,
      version: @version,
      elixir: "~> 1.18",
      start_permanent: Mix.env() == :prod,
      deps: tooling(deps()) ++ laws_deps(),
      elixirc_paths: elixirc_paths(Mix.env()),
      # Argus reads the beams the Elixir compiler just emitted, so it runs
      # last, and only where it is a dependency.
      compilers:
        Mix.compilers() ++
          if(Mix.env() in [:dev, :test] and tooling?(), do: [:argus], else: []),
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
      {:argus_beam, "~> 0.28.0", only: [:dev, :test], runtime: false},
      {:credo, "~> 1.7", only: [:dev, :test], runtime: false},
      {:dialyxir, "~> 1.4", only: [:dev, :test], runtime: false},
      {:ex_doc, "~> 0.35", only: :dev, runtime: false},
      {:presubmit, "~> 0.2.2", only: [:dev, :test], runtime: false},
      {:stream_data, "~> 1.0", only: [:dev, :test]}
    ]
  end

  # The workspace's tooling: argus, also run as the `:argus` compiler, and
  # presubmit's commit hooks. Both need Elixir 1.19 and OTP 28, newer than
  # the oldest toolchains burnish supports, which build without them.
  # They stay in `deps/0`'s list, where presubmit reads the dependencies.
  @tooling [:argus_beam, :presubmit]

  defp tooling(deps) do
    case tooling?() do
      true -> deps
      false -> Enum.reject(deps, &(elem(&1, 0) in @tooling))
    end
  end

  defp tooling?,
    do:
      Version.match?(System.version(), ">= 1.19.0") and
        String.to_integer(System.otp_release()) >= 28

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
          # upstream: {:lynx, github: "josevalim/lynx", ref: "2c7da1134dc7a65e4a5852935328cd0fa873d22a", only: :test}
          # The fork cuts off calls into a module that cannot be loaded,
          # which a law reaching `Enum.group_by/3` needs (`grouped_test.exs`).
          # It also carries upstream's fbe4558, without which Lynx's workers
          # never exit under glibc 2.39, so the laws hang on ubuntu-latest.
          {:lynx,
           github: "quinnwilton/lynx",
           ref: "49463a7f7b93850fb1280c485dc8712ba9983b6c",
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
      main: "readme",
      extras: [
        "README.md",
        "docs/how-it-works.md",
        "docs/research.md",
        "docs/lynx-limitations.md",
        "CHANGELOG.md"
      ],
      groups_for_extras: [
        Guides: ["docs/how-it-works.md"],
        Research: ["docs/research.md", "docs/lynx-limitations.md"]
      ],
      groups_for_modules: [
        Plugin: [Burnish.Formatter],
        "Proved path": [
          Burnish.Core,
          Burnish.Check,
          Burnish.Lower,
          Burnish.Rewrite,
          Burnish.Fusion,
          Burnish.Defaults,
          Burnish.Positions
        ],
        Search: [Burnish.Simplify, Burnish.EGraph, Burnish.UnionFind]
      ],
      source_ref: "v#{@version}",
      source_url: @source_url
    ]
  end
end
