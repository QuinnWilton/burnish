defmodule Burnish.EGraph do
  @moduledoc """
  The e-graph that searches for a simpler expression. It is untrusted:
  `Burnish.Check` replays what it finds.

  Every node has its own id and its children are the ids it was built
  from, so the term an id stands for (`term/2`) is fixed when it is
  added. Each union is recorded in a proof forest with its reason, a rule
  or congruence, and `explain/3` walks the forest to give the steps the
  checker replays.

  A rule's side condition holds of a class when some member's own syntax
  shows it, and `witnesses/2` keeps such a member per property. Rules are
  instantiated with witnesses, so the left side is a term the checker's
  syntactic analyses accept. The explanation carries the original
  subterm to that witness by congruence before the rule applies.
  """

  alias Burnish.{Check, Core, UnionFind}

  @typedoc "A node: a core form whose children are node ids."
  @type enode() :: tuple()

  @typedoc "Why two nodes are in one class."
  @type reason() :: {:rule, Check.rule()} | :congruence

  @type t() :: %__MODULE__{
          uf: UnionFind.t(),
          nodes: %{non_neg_integer() => enode()},
          memo: %{enode() => non_neg_integer()},
          forest: %{non_neg_integer() => [{non_neg_integer(), reason(), :forward | :backward}]},
          next: non_neg_integer()
        }

  defstruct uf: UnionFind.new(), nodes: %{}, memo: %{}, forest: %{}, next: 0

  @doc "An empty e-graph."
  @spec new() :: t()
  def new, do: %__MODULE__{}

  @doc "Adds `term`, returning the id of the node that stands for it exactly."
  @spec add(t(), Core.t()) :: {t(), non_neg_integer()}
  def add(g, {:lit, _} = term), do: add_node(g, term)
  def add(g, {:var, _} = term), do: add_node(g, term)
  def add(g, {:call, _} = term), do: add_node(g, term)
  def add(g, {:subject} = term), do: add_node(g, term)
  def add(g, {:fail} = term), do: add_node(g, term)

  def add(g, {:match, p, t, e}) do
    {g, t} = add(g, t)
    {g, e} = add(g, e)
    add_node(g, {:match, p, t, e})
  end

  def add(g, {:tuple, l}) do
    {g, l} = add(g, l)
    add_node(g, {:tuple, l})
  end

  def add(g, {tag, a, b}) when tag in [:case, :cons] do
    {g, a} = add(g, a)
    {g, b} = add(g, b)
    add_node(g, {tag, a, b})
  end

  def add(g, {:op, op, a, b}) do
    {g, a} = add(g, a)
    {g, b} = add(g, b)
    add_node(g, {:op, op, a, b})
  end

  def add(g, {:not, a}) do
    {g, a} = add(g, a)
    add_node(g, {:not, a})
  end

  def add(g, {tag, a, b}) when tag in [:and, :or] do
    {g, a} = add(g, a)
    {g, b} = add(g, b)
    add_node(g, {tag, a, b})
  end

  def add(g, {:if, c, t, e}) do
    {g, c} = add(g, c)
    {g, t} = add(g, t)
    {g, e} = add(g, e)
    add_node(g, {:if, c, t, e})
  end

  defp add_node(g, node) do
    case g.memo do
      %{^node => id} ->
        {g, id}

      _ ->
        id = g.next

        g = %{
          g
          | nodes: Map.put(g.nodes, id, node),
            memo: Map.put(g.memo, node, id),
            next: id + 1
        }

        {g, id}
    end
  end

  @doc "The term node `id` stands for."
  @spec term(t(), non_neg_integer()) :: Core.t()
  def term(g, id), do: g.nodes |> Map.fetch!(id) |> map_children(&term(g, &1))

  @doc "The root of `id`'s class."
  @spec find(t(), non_neg_integer()) :: non_neg_integer()
  def find(g, id), do: UnionFind.find(g.uf, id)

  @doc "Merges the classes of `from` and `to`, recording why."
  @spec union(t(), non_neg_integer(), non_neg_integer(), reason()) :: t()
  def union(g, from, to, reason) do
    if find(g, from) == find(g, to) do
      g
    else
      forest =
        g.forest
        |> Map.update(from, [{to, reason, :forward}], &[{to, reason, :forward} | &1])
        |> Map.update(to, [{from, reason, :backward}], &[{from, reason, :backward} | &1])

      %{g | uf: UnionFind.union(g.uf, from, to), forest: forest}
    end
  end

  @doc "Merges nodes whose children are in the same classes, until none are left."
  @spec rebuild(t()) :: t()
  def rebuild(g) do
    {g, merged?} =
      g.nodes
      |> Enum.group_by(fn {_id, node} -> map_children(node, &find(g, &1)) end, &elem(&1, 0))
      |> Enum.reduce({g, false}, fn {_canonical, [first | rest]}, acc ->
        Enum.reduce(rest, acc, fn id, {g, merged?} ->
          if find(g, id) == find(g, first),
            do: {g, merged?},
            else: {union(g, first, id, :congruence), true}
        end)
      end)

    if merged?, do: rebuild(g), else: g
  end

  @doc "The ids of every node, grouped by class root."
  @spec classes(t()) :: %{non_neg_integer() => [non_neg_integer()]}
  def classes(g), do: Enum.group_by(Map.keys(g.nodes), &find(g, &1))

  @doc """
  For each class, a member term showing each property it can: `:any`
  (some term), `:int` (`Core.integer?/1`), `:total` (`Core.total?/1`),
  `:int_total` (both at once) and `:bool` (`Core.boolean?/1`). The
  smallest found is kept.
  """
  @spec witnesses(t()) :: %{non_neg_integer() => %{atom() => Core.t()}}
  def witnesses(g), do: witnesses(g, %{})

  defp witnesses(g, known) do
    next =
      Enum.reduce(g.nodes, known, fn {id, node}, acc ->
        root = find(g, id)

        node
        |> map_children(&Map.get(acc, find(g, &1), %{}))
        |> candidates()
        |> Enum.reduce(acc, fn {prop, term}, acc ->
          Map.update(acc, root, %{prop => term}, fn props ->
            Map.update(props, prop, term, &smaller(&1, term))
          end)
        end)
      end)

    if next == known, do: known, else: witnesses(g, next)
  end

  defp smaller(a, b), do: if(size(b) < size(a), do: b, else: a)

  # `node`'s children are its children's witnesses. Each property is
  # decided by `Core` on the term built here.
  defp candidates(node) do
    [:any, :int, :total, :int_total, :bool]
    |> Enum.flat_map(fn prop ->
      case build(node, prop) do
        nil -> []
        term -> [{prop, term}]
      end
    end)
    |> Enum.filter(fn {prop, term} -> shows?(prop, term) end)
  end

  defp shows?(:any, _term), do: true
  defp shows?(:int, term), do: Core.integer?(term)
  defp shows?(:total, term), do: Core.total?(term)
  defp shows?(:int_total, term), do: Core.integer?(term) and Core.total?(term)
  defp shows?(:bool, term), do: Core.boolean?(term)

  defp build({:lit, _} = node, _prop), do: node
  defp build({:var, _} = node, _prop), do: node
  defp build({:call, _} = node, _prop), do: node
  defp build({:subject} = node, _prop), do: node
  defp build({:fail} = node, _prop), do: node
  defp build({:match, p, t, e}, _prop), do: pick([{t, :any}, {e, :any}], &{:match, p, &1, &2})
  defp build({:tuple, l}, _prop), do: pick([{l, :any}], &{:tuple, &1})

  defp build({tag, a, b}, _prop) when tag in [:case, :cons],
    do: pick([{a, :any}, {b, :any}], &{tag, &1, &2})

  defp build({:op, op, a, b}, prop) do
    need = op_need(op, prop)
    pick([{a, need}, {b, need}], &{:op, op, &1, &2})
  end

  defp build({:not, a}, prop), do: pick([{a, total_need(prop)}], &{:not, &1})

  defp build({tag, a, b}, prop) when tag in [:and, :or] do
    need = if prop == :bool, do: :bool, else: total_need(prop)
    pick([{a, need}, {b, need}], &{tag, &1, &2})
  end

  defp build({:if, c, t, e}, prop) do
    branch = if prop in [:int, :int_total, :bool], do: prop, else: total_need(prop)
    pick([{c, total_need(prop)}, {t, branch}, {e, branch}], &{:if, &1, &2, &3})
  end

  defp op_need(:eq, prop), do: total_need(prop)
  defp op_need(:ne, prop), do: total_need(prop)
  defp op_need(compare, prop) when compare in [:lt, :gt, :le, :ge], do: total_need(prop)
  defp op_need(_arith, prop) when prop in [:total, :int_total], do: :int_total
  defp op_need(_arith, :int), do: :int
  defp op_need(_arith, prop) when prop in [:any, :bool], do: :any

  defp total_need(prop) when prop in [:total, :int_total], do: :total
  defp total_need(_prop), do: :any

  # `needs` pairs each child's witnesses with the property it must show.
  defp pick(needs, build) do
    terms = Enum.map(needs, fn {witnesses, need} -> Map.get(witnesses, need) end)
    if !Enum.any?(terms, &is_nil/1), do: apply(build, terms)
  end

  @doc """
  The steps that turn the term `from` stands for into the term `to`
  stands for, as `Burnish.Check` replays them, or `:error` if the two are
  not in one class.
  """
  @spec explain(t(), non_neg_integer(), non_neg_integer()) :: {:ok, [Check.step()]} | :error
  def explain(g, from, to), do: explain(g, from, to, [])

  defp explain(_g, id, id, _path), do: {:ok, []}

  defp explain(g, from, to, path) do
    with {:ok, edges} <- forest_path(g, from, to) do
      Enum.reduce_while(edges, {:ok, []}, fn edge, {:ok, acc} ->
        case edge_steps(g, edge, path) do
          {:ok, steps} -> {:cont, {:ok, acc ++ steps}}
          :error -> {:halt, :error}
        end
      end)
    end
  end

  defp edge_steps(_g, {_x, _y, {:rule, rule}, :forward}, path), do: {:ok, [{rule, path}]}

  defp edge_steps(g, {_x, y, {:rule, rule}, :backward}, path),
    do: {:ok, [{:back, rule, path, term(g, y)}]}

  defp edge_steps(g, {x, y, :congruence, _direction}, path) do
    pairs = Enum.zip(children(Map.fetch!(g.nodes, x)), children(Map.fetch!(g.nodes, y)))

    pairs
    |> Enum.with_index(1)
    |> Enum.reduce_while({:ok, []}, fn {{a, b}, i}, {:ok, acc} ->
      case explain(g, a, b, path ++ [i]) do
        {:ok, steps} -> {:cont, {:ok, acc ++ steps}}
        :error -> {:halt, :error}
      end
    end)
  end

  # The forest is a tree on each class, so a breadth-first search finds
  # the one path.
  defp forest_path(g, from, to), do: bfs(g, :queue.from_list([from]), %{from => nil}, to)

  defp bfs(g, queue, seen, to) do
    case :queue.out(queue) do
      {:empty, _} ->
        :error

      {{:value, ^to}, _} ->
        {:ok, unwind(seen, to, [])}

      {{:value, x}, queue} ->
        {queue, seen} =
          g.forest
          |> Map.get(x, [])
          |> Enum.reduce({queue, seen}, fn {y, reason, direction}, {queue, seen} ->
            if Map.has_key?(seen, y),
              do: {queue, seen},
              else: {:queue.in(y, queue), Map.put(seen, y, {x, reason, direction})}
          end)

        bfs(g, queue, seen, to)
    end
  end

  defp unwind(seen, node, acc) do
    case Map.fetch!(seen, node) do
      nil -> acc
      {prev, reason, direction} -> unwind(seen, prev, [{prev, node, reason, direction} | acc])
    end
  end

  @doc "The size of a term, the cost extraction minimises."
  @spec size(Core.t()) :: pos_integer()
  def size({:lit, _}), do: 1
  def size({:var, _}), do: 1
  def size({:call, _}), do: 1
  def size({:subject}), do: 1
  def size({:fail}), do: 1
  def size(term), do: term |> children() |> Enum.map(&size/1) |> Enum.sum() |> Kernel.+(1)

  @doc "The children of a node or term, in order."
  @spec children(tuple()) :: list()
  def children({:lit, _}), do: []
  def children({:var, _}), do: []
  def children({:call, _}), do: []
  def children({:op, _op, a, b}), do: [a, b]
  def children({:not, a}), do: [a]
  def children({tag, a, b}) when tag in [:and, :or], do: [a, b]
  def children({:if, c, t, e}), do: [c, t, e]
  def children({:subject}), do: []
  def children({:fail}), do: []
  def children({:match, _p, t, e}), do: [t, e]
  def children({:tuple, l}), do: [l]
  def children({tag, a, b}) when tag in [:case, :cons], do: [a, b]

  defp map_children({:lit, _} = node, _fun), do: node
  defp map_children({:var, _} = node, _fun), do: node
  defp map_children({:call, _} = node, _fun), do: node
  defp map_children({:op, op, a, b}, fun), do: {:op, op, fun.(a), fun.(b)}
  defp map_children({:not, a}, fun), do: {:not, fun.(a)}
  defp map_children({tag, a, b}, fun) when tag in [:and, :or], do: {tag, fun.(a), fun.(b)}
  defp map_children({:if, c, t, e}, fun), do: {:if, fun.(c), fun.(t), fun.(e)}
  defp map_children({:subject} = node, _fun), do: node
  defp map_children({:fail} = node, _fun), do: node
  defp map_children({:match, p, t, e}, fun), do: {:match, p, fun.(t), fun.(e)}
  defp map_children({:tuple, l}, fun), do: {:tuple, fun.(l)}
  defp map_children({tag, a, b}, fun) when tag in [:case, :cons], do: {tag, fun.(a), fun.(b)}
end
