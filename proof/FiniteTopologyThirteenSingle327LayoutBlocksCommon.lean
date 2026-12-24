module

public import FiniteTopologyR192IndexedLayoutGate

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor.Single327Blocks

open ObstructionStructure WeakDeletionLevelLayouts
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def blockRows (base : List Nat) : List Rows :=
  (listsNondecreasing (nextMasks base) 7).map (fun suffix => rowsFromLower 12 (base ++ suffix))

def countNondecreasing (choices : List Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (choices.map (fun first => countNondecreasing (choices.filter (fun later => decide (first ≤ later))) k)).sum

theorem length_nondecreasing (choices : List Nat) (k : Nat) :
    (listsNondecreasing choices k).length = countNondecreasing choices k := by
  induction k generalizing choices with
  | zero => rfl
  | succ k ih =>
    simp only [listsNondecreasing, countNondecreasing, List.length_flatMap, List.map_map,
      Function.comp_def, List.length_map, ih]

theorem drop_past {α : Type} {left right : List α} {i len : Nat}
    (size : left.length = len) (past : len ≤ i) :
    (left ++ right).drop i = right.drop (i - len) := by
  have empty : left.drop i = [] := List.drop_of_length_le (by simpa only [size] using past)
  simp only [List.drop_append, empty, List.nil_append, size]

theorem slice_left {α : Type} {left right : List α} {i width len : Nat}
    (size : left.length = len) (fits : i + width ≤ len) :
    ((left ++ right).drop i).take width = (left.drop i).take width := by
  rw [List.drop_append, List.take_append_of_le_length]
  simp only [List.length_drop, size]
  omega

theorem slice_crossing {α : Type} {left right : List α} {i width len : Nat}
    (size : left.length = len) (begins : i ≤ len) (ends : len ≤ i + width) :
    ((left ++ right).drop i).take width = left.drop i ++ right.take (width - (len - i)) := by
  have zero : i - len = 0 := by omega
  have long : (left.drop i).length ≤ width := by simp only [List.length_drop, size]; omega
  rw [List.drop_append, size, zero, List.drop_zero, List.take_append,
      List.take_of_length_le long, List.length_drop, size]

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor.Single327Blocks
