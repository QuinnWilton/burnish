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
-/

namespace DefaultsLaws

open Lynx

/-- The empty binary, as `""` translates. -/
abbrev empty : Term := .bitstring ⟨#[]⟩ 0 (Term.Bitstring.valid_aligned _)

theorem map_get (m k : Term) :
    Elixir.Map.«get/2» m k = Elixir.Map.«get/3» m k (.atom "nil") := rfl

theorem map_pop (m k : Term) :
    Elixir.Map.«pop/2» m k = Elixir.Map.«pop/3» m k (.atom "nil") := rfl

theorem keyword_get (kw k : Term) :
    Elixir.Keyword.«get/2» kw k = Elixir.Keyword.«get/3» kw k (.atom "nil") := rfl

theorem keyword_pop (kw k : Term) :
    Elixir.Keyword.«pop/2» kw k = Elixir.Keyword.«pop/3» kw k (.atom "nil") := rfl

theorem list_first (l : Term) :
    Elixir.List.«first/1» l = Elixir.List.«first/2» l (.atom "nil") := rfl

theorem process_get (d : Dispatcher) (k : Term) :
    Elixir.Process.«get/1» d k = Elixir.Process.«get/2» d k (.atom "nil") := rfl

theorem enum_at (d : Dispatcher) (xs i : Term) :
    Elixir.Enum.«at/2» d xs i = Elixir.Enum.«at/3» d xs i (.atom "nil") := rfl

theorem enum_find (d : Dispatcher) (xs f : Term) :
    Elixir.Enum.«find/2» d xs f = Elixir.Enum.«find/3» d xs (.atom "nil") f := rfl

theorem enum_join (d : Dispatcher) (xs : Term) :
    Elixir.Enum.«join/1» d xs = Elixir.Enum.«join/2» d xs empty := rfl

theorem enum_map_join (d : Dispatcher) (xs f : Term) :
    Elixir.Enum.«map_join/2» d xs f = Elixir.Enum.«map_join/3» d xs empty f := rfl

theorem enum_with_index (d : Dispatcher) (xs : Term) :
    Elixir.Enum.«with_index/1» d xs = Elixir.Enum.«with_index/2» d xs (.integer 0) := rfl

theorem enum_chunk_every (xs n k : Term) :
    Elixir.Enum.«chunk_every/3» xs n k = Elixir.Enum.«chunk_every/4» xs n k .nil := rfl

theorem enum_sort_by (xs f : Term) :
    Elixir.Enum.«sort_by/2» xs f = Elixir.Enum.«sort_by/3» xs f (.atom "asc") := rfl

theorem exception_format (k p : Term) :
    Elixir.Exception.«format/2» k p = Elixir.Exception.«format/3» k p .nil := rfl

theorem exception_normalize (k p : Term) :
    Elixir.Exception.«normalize/2» k p = Elixir.Exception.«normalize/3» k p .nil := rfl

theorem float_ceil (x : Term) :
    Elixir.Float.«ceil/1» x = Elixir.Float.«ceil/2» x (.integer 0) := rfl

theorem float_floor (x : Term) :
    Elixir.Float.«floor/1» x = Elixir.Float.«floor/2» x (.integer 0) := rfl

theorem float_round (x : Term) :
    Elixir.Float.«round/1» x = Elixir.Float.«round/2» x (.integer 0) := rfl

theorem integer_parse (s : Term) :
    Elixir.Integer.«parse/1» s = Elixir.Integer.«parse/2» s (.integer 10) := rfl

theorem option_parser_next (argv : Term) :
    Elixir.OptionParser.«next/1» argv = Elixir.OptionParser.«next/2» argv .nil := rfl

theorem option_parser_parse (argv : Term) :
    Elixir.OptionParser.«parse/1» argv = Elixir.OptionParser.«parse/2» argv .nil := rfl

theorem stream_chunk_every (xs n k : Term) :
    Elixir.Stream.«chunk_every/3» xs n k = Elixir.Stream.«chunk_every/4» xs n k .nil := rfl

end DefaultsLaws
