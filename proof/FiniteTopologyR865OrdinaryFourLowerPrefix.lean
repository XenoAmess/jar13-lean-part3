module

public import FiniteTopologyLSWeakDeletionFullRankPrefixRejection
public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourData
public import FiniteTopologyLSWeakDeletionHighTargetLowDim435OriginalLowerRosterData

@[expose] public section
namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure

private theorem allNonzeroSuffix_of_uniform
    {steps : Nat} {head : Rows} {test : Rows → Bool}
    (accepted : ∀ suffix : Rows, suffix.length = steps → test (head ++ suffix) = true) :
    allNonzeroSuffix steps head test = true := by
  induction steps generalizing head with
  | zero => simpa [allNonzeroSuffix] using accepted [] rfl
  | succ count ih =>
      apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
      intro mask _
      apply ih
      intro suffix length
      simpa only [List.append_assoc, List.singleton_append] using
        accepted (mask :: suffix) (by simp [length])

/-- A layer permutation decreasing the known lower prefix safely discards its every completion. -/
theorem ordinaryFourLowerSuffix_of_decreasing_prefix
    {k m steps : Nat} {head permutation : Rows} {roster : List Rows}
    (length : head.length + steps = k+m)
    (permitted : permutation ∈ lowerPermutations k m)
    (keepsPrefix : ∀ i : Fin head.length, permutation.idxOf i.val < head.length)
    (smaller : lexLess (movePrefix head.length head permutation) head = true) :
    allNonzeroSuffix steps head
      (fun lower => (roster.any fun row => row == lower) || !canonicalLowerCheck k m lower) = true := by
  apply allNonzeroSuffix_of_uniform
  intro suffix suffixLen
  have layout : (head ++ suffix).length = k+m := by
    simpa only [List.length_append, suffixLen] using length
  have same : (head ++ suffix).take head.length = head := List.take_left
  have reduced := moved_full_rank_lt_of_prefix
    (show head.length ≤ k+m by omega) layout keepsPrefix
    same smaller
  have negative : canonicalLowerCheck k m (head ++ suffix) = false := by
    apply Bool.eq_false_iff.mpr
    intro canonical
    have failed := List.all_eq_true.mp canonical permutation permitted
    simp [reduced] at failed
  simp only [negative, Bool.not_false, Bool.or_true]

#print axioms ordinaryFourLowerSuffix_of_decreasing_prefix
end FiniteTopology.SortedLayerCatalogue