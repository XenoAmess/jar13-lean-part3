module

public import FiniteTopologyTwelveSixFourPairTemplateCut

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual

open R490FloorChecks R490FloorChecks.CoverGate WeakDeletionLevelLayouts Prefix

theorem allCoverTopsSorted_imp (head : Nat) (choices : List (Nat × Nat)) (k : Nat)
    (state : CoverState) (test test' : List Nat → Bool)
    (promote : ∀ tail, test tail = true → test' tail = true)
    (checked : allCoverTopsSorted head choices k state test = true) :
    allCoverTopsSorted head choices k state test' = true := by
  match k, choices with
  | 0, choices =>
    rw [allCoverTopsSorted] at checked ⊢
    exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp checked).imp id (promote []))
  | 1, choices =>
    rw [allCoverTopsSorted] at checked ⊢
    by_cases invalid : (!allCovered head (state.once ||| state.twice)) = true
    · simp only [if_pos invalid]
    · rw [if_neg invalid] at checked ⊢
      apply List.all_eq_true.mpr
      intro last inChoices
      have applies := List.all_eq_true.mp checked last inChoices
      exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp applies).imp id (promote [last.1]))
  | k+2, [] => rw [allCoverTopsSorted]
  | k+2, first::more =>
    rw [allCoverTopsSorted] at checked ⊢
    obtain ⟨take, skip⟩ := Bool.and_eq_true_iff.mp checked
    exact Bool.and_eq_true_iff.mpr
      ⟨allCoverTopsSorted_imp head (first::more) (k+1) (state.add first.2)
          (fun tail => test (first.1::tail)) (fun tail => test' (first.1::tail))
          (fun tail => promote (first.1::tail)) take,
        allCoverTopsSorted_imp head more (k+2) state test test' promote skip⟩
termination_by k + choices.length

theorem sixTipCoveredPrefix_of_plain {m : Nat} {buckets : Array (List SourceAddress)} {base : Rows}
    (checked : coveredPrefixAll 12 6 (archivedRowCheck m 6 buckets) base = true) :
    sixTipCoveredPrefix m buckets base = true := by
  rw [sixTipCoveredPrefix_eq]
  unfold coveredPrefixAll at checked
  refine allCoverTopsSorted_imp _ _ _ _ _ _ ?_ checked
  intro tail after
  apply Bool.or_eq_true_iff.mpr
  exact Or.inr (by simpa only [archivedRowCheckFast_eq] using after)

theorem sixTipCoveredSlice_of_plain {m t lo hi : Nat} {buckets : Array (List SourceAddress)}
    (checked : ((prefixes m t).toArray.extract lo hi).all
      (coveredPrefixAll 12 6 (archivedRowCheck m 6 buckets)) = true) :
    ((prefixes m t).toArray.extract lo hi).all (sixTipCoveredPrefix m buckets) = true := by
  rw [← Array.all_toList] at checked ⊢
  apply List.all_eq_true.mpr
  intro base listed
  exact sixTipCoveredPrefix_of_plain (List.all_eq_true.mp checked base listed)

theorem sixTipCoveredSlice_of_no_layout {m t lo hi : Nat} {buckets : Array (List SourceAddress)}
    (checked : ((prefixes m t).toArray.extract lo hi).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true) :
    ((prefixes m t).toArray.extract lo hi).all (sixTipCoveredPrefix m buckets) = true := by
  rw [← Array.all_toList] at checked ⊢
  apply List.all_eq_true.mpr
  intro base listed
  have empty := List.all_eq_true.mp checked base listed
  rw [sixTipCoveredPrefix_eq]
  unfold coveredPrefixAll at empty
  refine allCoverTopsSorted_imp _ _ _ _ _ _ ?_ empty
  intro _ impossible
  contradiction

#print axioms allCoverTopsSorted_imp
#print axioms sixTipCoveredSlice_of_plain
#print axioms sixTipCoveredSlice_of_no_layout

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual
