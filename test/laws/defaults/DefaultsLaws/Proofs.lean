module

public import Elixir.Burnish.DefaultsLawsTest

@[expose] public section

/-!
A function declared with a default argument is compiled as two, the
shorter one calling the longer with the default, so a call passing the
default explicitly runs the same code as one leaving it out. Each
theorem states that of one entry of `Burnish.Defaults.defaults/0`, as an
equation between the two functions Lynx translates: whatever the
arguments, and whatever calling them does, the shorter function is the
longer one applied to the default.

Each is proved by rewriting with the shorter function's definition, never
by `rfl`: Lynx translates a longer function it cuts off as a constant
that ignores its arguments, and `rfl` would equate it applied to any
default at all. Rewriting leaves the longer function applied to the
translated default on the left, which closes the goal only when it is
the same term as the one stated.
-/

namespace DefaultsLaws

open Lynx

/-- The empty binary, as `""` translates. -/
abbrev empty : Term := .bitstring ⟨#[]⟩ 0 (Term.Bitstring.valid_aligned _)

theorem map_get (m k : Term) :
    Elixir.Map.«get/2» m k = Elixir.Map.«get/3» m k (.atom "nil") := by rw [Elixir.Map.«get/2»]

theorem map_pop (m k : Term) :
    Elixir.Map.«pop/2» m k = Elixir.Map.«pop/3» m k (.atom "nil") := by rw [Elixir.Map.«pop/2»]

theorem keyword_get (kw k : Term) :
    Elixir.Keyword.«get/2» kw k = Elixir.Keyword.«get/3» kw k (.atom "nil") := by rw [Elixir.Keyword.«get/2»]

theorem keyword_pop (kw k : Term) :
    Elixir.Keyword.«pop/2» kw k = Elixir.Keyword.«pop/3» kw k (.atom "nil") := by rw [Elixir.Keyword.«pop/2»]

theorem list_first (l : Term) :
    Elixir.List.«first/1» l = Elixir.List.«first/2» l (.atom "nil") := by rw [Elixir.List.«first/1»]

theorem process_get (d : Dispatcher) (k : Term) :
    Elixir.Process.«get/1» d k = Elixir.Process.«get/2» d k (.atom "nil") := by rw [Elixir.Process.«get/1»]

theorem enum_at (d : Dispatcher) (xs i : Term) :
    Elixir.Enum.«at/2» d xs i = Elixir.Enum.«at/3» d xs i (.atom "nil") := by rw [Elixir.Enum.«at/2»]

theorem enum_find (d : Dispatcher) (xs f : Term) :
    Elixir.Enum.«find/2» d xs f = Elixir.Enum.«find/3» d xs (.atom "nil") f := by rw [Elixir.Enum.«find/2»]

theorem enum_join (d : Dispatcher) (xs : Term) :
    Elixir.Enum.«join/1» d xs = Elixir.Enum.«join/2» d xs empty := by rw [Elixir.Enum.«join/1»]

theorem enum_map_join (d : Dispatcher) (xs f : Term) :
    Elixir.Enum.«map_join/2» d xs f = Elixir.Enum.«map_join/3» d xs empty f := by rw [Elixir.Enum.«map_join/2»]

theorem enum_with_index (d : Dispatcher) (xs : Term) :
    Elixir.Enum.«with_index/1» d xs = Elixir.Enum.«with_index/2» d xs (.integer 0) := by rw [Elixir.Enum.«with_index/1»]

theorem enum_chunk_every (xs n k : Term) :
    Elixir.Enum.«chunk_every/3» xs n k = Elixir.Enum.«chunk_every/4» xs n k .nil := by rw [Elixir.Enum.«chunk_every/3»]

theorem enum_sort_by (xs f : Term) :
    Elixir.Enum.«sort_by/2» xs f = Elixir.Enum.«sort_by/3» xs f (.atom "asc") := by rw [Elixir.Enum.«sort_by/2»]

theorem exception_format (k p : Term) :
    Elixir.Exception.«format/2» k p = Elixir.Exception.«format/3» k p .nil := by rw [Elixir.Exception.«format/2»]

theorem exception_normalize (k p : Term) :
    Elixir.Exception.«normalize/2» k p = Elixir.Exception.«normalize/3» k p .nil := by rw [Elixir.Exception.«normalize/2»]

theorem float_ceil (x : Term) :
    Elixir.Float.«ceil/1» x = Elixir.Float.«ceil/2» x (.integer 0) := by rw [Elixir.Float.«ceil/1»]

theorem float_floor (x : Term) :
    Elixir.Float.«floor/1» x = Elixir.Float.«floor/2» x (.integer 0) := by rw [Elixir.Float.«floor/1»]

theorem float_round (x : Term) :
    Elixir.Float.«round/1» x = Elixir.Float.«round/2» x (.integer 0) := by rw [Elixir.Float.«round/1»]

theorem integer_parse (s : Term) :
    Elixir.Integer.«parse/1» s = Elixir.Integer.«parse/2» s (.integer 10) := by rw [Elixir.Integer.«parse/1»]

theorem option_parser_next (argv : Term) :
    Elixir.OptionParser.«next/1» argv = Elixir.OptionParser.«next/2» argv .nil := by rw [Elixir.OptionParser.«next/1»]

theorem option_parser_parse (argv : Term) :
    Elixir.OptionParser.«parse/1» argv = Elixir.OptionParser.«parse/2» argv .nil := by rw [Elixir.OptionParser.«parse/1»]

theorem stream_chunk_every (xs n k : Term) :
    Elixir.Stream.«chunk_every/3» xs n k = Elixir.Stream.«chunk_every/4» xs n k .nil := by rw [Elixir.Stream.«chunk_every/3»]

theorem access_key (k : Term) :
    Elixir.Access.«key/1» k = Elixir.Access.«key/2» k (.atom "nil") := by rw [Elixir.Access.«key/1»]

theorem application_get_env (a k : Term) :
    Elixir.Application.«get_env/2» a k = Elixir.Application.«get_env/3» a k (.atom "nil") := by rw [Elixir.Application.«get_env/2»]

theorem exception_format_banner (k p : Term) :
    Elixir.Exception.«format_banner/2» k p = Elixir.Exception.«format_banner/3» k p .nil := by rw [Elixir.Exception.«format_banner/2»]

theorem file_open (p : Term) :
    Elixir.File.«open/1» p = Elixir.File.«open/2» p .nil := by rw [Elixir.File.«open/1»]

theorem list_keysort (l i : Term) :
    Elixir.List.«keysort/2» l i = Elixir.List.«keysort/3» l i (.atom "asc") := by rw [Elixir.List.«keysort/2»]

theorem module_get_attribute (m k : Term) :
    Elixir.Module.«get_attribute/2» m k = Elixir.Module.«get_attribute/3» m k (.atom "nil") := by rw [Elixir.Module.«get_attribute/2»]

theorem system_get_env (v : Term) :
    Elixir.System.«get_env/1» v = Elixir.System.«get_env/2» v (.atom "nil") := by rw [Elixir.System.«get_env/1»]

end DefaultsLaws
