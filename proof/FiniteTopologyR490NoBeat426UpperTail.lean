module

public import FiniteTopologyR490CoverGateUniform
public import FiniteTopologyR490CoverGatePrefixShards
public import FiniteTopologyR490NoBeat426OriginalLastChoice
public import FiniteTopologyR490NoBeatLightBridge

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts CoverGate

private theorem columnCountOfUpperDegree {n : Nat} (masks : List Nat)
    (width : masks.length = n) (i : Fin n) :
    Light.upperDegree n (Light.rowsFromLowerFast n masks) i.val =
      masks.countP (fun col => col.testBit i.val) := by
  have columns : (List.finRange n).map (fun j => masks[j.val]?.getD 0) = masks := by
    subst n
    apply List.ext_getElem (by simp)
    intro j lhs rhs
    simp
  unfold Light.upperDegree
  rw [← List.countP_eq_length_filter]
  calc
    _ = (List.finRange n).countP (fun j => (masks[j.val]?.getD 0).testBit i.val) := by
      apply List.countP_congr
      intro j _
      rw [beq_iff_eq, lightRowsFromLower_eq]
      change strict (rowsFromLower n masks) i.val j.val = true ↔ _
      rw [strict_rowsFromLower n masks i j]
    _ = masks.countP (fun col => col.testBit i.val) := by
      conv_rhs => rw [← columns, List.countP_map]
      rfl

private theorem first426_unbalanced_minima (tops : List Nat) (length : tops.length = 6)
    (allPresent : ∀ col ∈ tops, col.testBit 1 = true) :
    Light.minimaDegreeSorted 12 4 (Light.rowsFromLowerFast 12 (first426Base ++ tops)) = false := by
  have width : (first426Base ++ tops).length = 12 := by simp only [List.length_append, length]; decide
  have coverSecond := (List.countP_eq_length (l := tops) (p := fun col => col.testBit 1)).mpr allPresent
  have coverThird : tops.countP (fun col => col.testBit 2) ≤ 6 :=
    List.countP_le_length.trans_eq length
  have degreeSecond : Light.upperDegree 12 (Light.rowsFromLowerFast 12 (first426Base ++ tops)) 1 = 8 := by
    change Light.upperDegree 12 (Light.rowsFromLowerFast 12 (first426Base ++ tops)) (1 : Fin 12).val = 8
    rw [columnCountOfUpperDegree (first426Base ++ tops) width (1 : Fin 12), List.countP_append]
    change 2 + tops.countP (fun col => col.testBit 1) = 8
    omega
  have degreeThird : Light.upperDegree 12 (Light.rowsFromLowerFast 12 (first426Base ++ tops)) 2 ≤ 6 := by
    change Light.upperDegree 12 (Light.rowsFromLowerFast 12 (first426Base ++ tops)) (2 : Fin 12).val ≤ 6
    rw [columnCountOfUpperDegree (first426Base ++ tops) width (2 : Fin 12), List.countP_append]
    change 0 + tops.countP (fun col => col.testBit 2) ≤ 6
    simpa only [Nat.zero_add] using coverThird
  apply Bool.eq_false_iff.mpr
  intro sorted
  have constraint := List.all_eq_true.mp
    (List.all_eq_true.mp sorted 1 (by decide : 1 ∈ List.range 4)) 2 (by decide : 2 ∈ List.range 4)
  have possible : 8 ≤ Light.upperDegree 12 (Light.rowsFromLowerFast 12 (first426Base ++ tops)) 2 := by
    simpa only [show (1 : Nat) ≤ 2 by decide, decide_true, Bool.not_true, Bool.false_or,
      decide_eq_true_eq, degreeSecond] using constraint
  omega

def first426UpperTail : List (Nat × Nat) := first426Candidates.dropWhile (fun col => col.1 < 14)

theorem first426UpperTail_exact : first426UpperTail =
      [(14, 14), (15, 15), (23, 20), (27, 24), (31, 28), (39, 36),
       (43, 40), (47, 44),
       (51, 48), (55, 52), (59, 56), (63, 60)] := by
  decide +kernel

theorem original426FirstPrefixUpperTailCheck :
    allCoverTopsSorted first426Base.length first426UpperTail 6
      ((coverColumns first426Base first426Base).foldl CoverState.add initialCoverState)
      (fun tops => noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
        (rowsFromLowerFast 12 (first426Base ++ tops))) = true := by
  rw [first426UpperTail_exact, allCoverTopsSorted_eq]
  · apply allCoverTopsLast_of_uniform
    intro tops length available
    have hasSecondBit : ∀ col ∈ tops, col.testBit 1 = true := by
      intro col found
      obtain ⟨entry, listed, rfl⟩ := available col found
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have rowsEq : Light.rowsFromLowerFast 12 (first426Base ++ tops) =
        rowsFromLowerFast 12 (first426Base ++ tops) :=
      (lightRowsFromLower_eq _ _).trans (rowsFromLowerFast_eq _ _).symm
    rw [← rowsEq, ← lightNoBeatCheckFast_eq]
    simp only [Light.noBeatCheckFast, first426_unbalanced_minima tops length hasSecondBit,
      Bool.not_false, Bool.true_or]
  · decide +kernel

theorem first426UpperTail_startsAt : first426Candidates.drop 9 = first426UpperTail := by
  decide +kernel

theorem original426FirstPrefixComplete_of_firstNine
    (checkedFront : firstChoiceChecks first426Base.length 4
      ((coverColumns first426Base first426Base).foldl CoverState.add initialCoverState)
      (fun tops => noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
        (rowsFromLowerFast 12 (first426Base ++ tops))) 9 first426Candidates = true) :
    prefixCheckCoveredSorted 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys first426Base =
      true := by
  unfold prefixCheckCoveredSorted
  change allCoverTopsSorted first426Base.length first426Candidates (4 + 2)
    ((coverColumns first426Base first426Base).foldl CoverState.add initialCoverState)
    (fun tops => noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
      (rowsFromLowerFast 12 (first426Base ++ tops))) = true
  rw [allCoverTopsSorted_split_first _ 4 9, checkedFront, first426UpperTail_startsAt,
    original426FirstPrefixUpperTailCheck]
  rfl

#print axioms first426UpperTail_exact
#print axioms original426FirstPrefixUpperTailCheck
#print axioms original426FirstPrefixComplete_of_firstNine

end FiniteTopology.R490FloorChecks
