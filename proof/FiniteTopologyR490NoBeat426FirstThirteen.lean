module

public import FiniteTopologyR490NoBeat426UpperTail
import all FiniteTopologyR490NoBeat426UpperTail
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts CoverGate
open private columnCountOfUpperDegree from FiniteTopologyR490NoBeat426UpperTail

set_option maxRecDepth 25000

def first426StartingState : CoverState :=
  (coverColumns first426Base first426Base).foldl CoverState.add initialCoverState

def first426Test (tops : List Nat) : Bool :=
  noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
    (rowsFromLowerFast 12 (first426Base ++ tops))

def first426FromThirteen : List (Nat × Nat) := first426Candidates.drop 8

theorem first426FromThirteen_eq : first426FromThirteen = (13, 13) :: first426UpperTail := by
  decide +kernel

private theorem first426_reject_of_one_thirteen (remaining : List Nat) (length : remaining.length = 5)
    (allPresent : ∀ col ∈ remaining, col.testBit 1 = true) :
    first426Test (13 :: remaining) = true := by
  let columns := first426Base ++ (13 :: remaining)
  have width : columns.length = 12 := by simp only [columns, List.length_append, List.length_cons, length]; decide
  have countSecond := (List.countP_eq_length (l := remaining) (p := fun col => col.testBit 1)).mpr allPresent
  have countThird : (13 :: remaining).countP (fun col => col.testBit 2) ≤ 6 :=
    List.countP_le_length.trans_eq (by simp only [List.length_cons, length])
  have degreeSecond : Light.upperDegree 12 (Light.rowsFromLowerFast 12 columns) 1 = 7 := by
    change Light.upperDegree 12 (Light.rowsFromLowerFast 12 columns) (1 : Fin 12).val = 7
    rw [columnCountOfUpperDegree columns width (1 : Fin 12)]
    unfold columns
    rw [List.countP_append, List.countP_cons]
    change 2 + (remaining.countP (fun col => col.testBit 1) + 0) = 7
    omega
  have degreeThird : Light.upperDegree 12 (Light.rowsFromLowerFast 12 columns) 2 ≤ 6 := by
    change Light.upperDegree 12 (Light.rowsFromLowerFast 12 columns) (2 : Fin 12).val ≤ 6
    rw [columnCountOfUpperDegree columns width (2 : Fin 12)]
    unfold columns
    rw [List.countP_append]
    change 0 + (13 :: remaining).countP (fun col => col.testBit 2) ≤ 6
    simpa only [Nat.zero_add] using countThird
  have rejected : Light.minimaDegreeSorted 12 4 (Light.rowsFromLowerFast 12 columns) = false := by
    apply Bool.eq_false_iff.mpr
    intro sorted
    have constraint := List.all_eq_true.mp
      (List.all_eq_true.mp sorted 1 (by decide : 1 ∈ List.range 4)) 2 (by decide : 2 ∈ List.range 4)
    have possible : 7 ≤ Light.upperDegree 12 (Light.rowsFromLowerFast 12 columns) 2 := by
      simpa only [show (1 : Nat) ≤ 2 by decide, decide_true, Bool.not_true, Bool.false_or,
        decide_eq_true_eq, degreeSecond] using constraint
    omega
  have rowsEq : Light.rowsFromLowerFast 12 columns = rowsFromLowerFast 12 columns :=
    (lightRowsFromLower_eq _ _).trans (rowsFromLowerFast_eq _ _).symm
  change noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
    (rowsFromLowerFast 12 columns) = true
  rw [← rowsEq, ← lightNoBeatCheckFast_eq]
  simp only [Light.noBeatCheckFast, rejected, Bool.not_false, Bool.true_or]

theorem first426AfterOneThirteenHigherColumns :
    allCoverTopsSorted first426Base.length first426UpperTail 5
      (first426StartingState.add 13) (fun rest => first426Test (13 :: rest)) = true := by
  rw [first426UpperTail_exact, allCoverTopsSorted_eq]
  · apply allCoverTopsLast_of_uniform
    intro tops length available
    apply first426_reject_of_one_thirteen tops length
    intro col listed
    obtain ⟨entry, present, rfl⟩ := available col listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · decide +kernel

#print axioms first426FromThirteen_eq
#print axioms first426AfterOneThirteenHigherColumns

end FiniteTopology.R490FloorChecks
