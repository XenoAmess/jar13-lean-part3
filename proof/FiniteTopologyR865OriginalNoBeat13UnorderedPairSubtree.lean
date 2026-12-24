module

public import FiniteTopologyR865OriginalNoBeat13RosterSubtree

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat

open R490FloorChecks R490FloorChecks.CoverGate WeakDeletionLevelLayouts WeakDeletionMaskedBeat

def originalUnorderedPairCheck {n : Nat} (up down : Vector Nat n) (tips : List (Fin n)) : Bool :=
  tips.any fun a => tips.any fun b =>
    decide (a < b) && maskedGreedy up down n (pairMask down a b)

theorem originalUnorderedPairCheck_eq {n : Nat} (up down : Vector Nat n) (tips : List (Fin n)) :
    originalUnorderedPairCheck up down tips =
      (tips.any fun a => tips.any fun b => (a != b) && maskedGreedy up down n (pairMask down a b)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [originalUnorderedPairCheck, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, bne_iff_ne]
  constructor
  · rintro ⟨a, aListed, b, bListed, ordered, greedy⟩
    exact ⟨a, aListed, b, bListed, ne_of_lt ordered, greedy⟩
  · rintro ⟨a, aListed, b, bListed, distinct, greedy⟩
    rcases lt_or_gt_of_ne distinct with forward | backward
    · exact ⟨a, aListed, b, bListed, forward, greedy⟩
    · have symmetric : pairMask down b a = pairMask down a b := by
        unfold pairMask
        exact Nat.or_comm _ _
      refine ⟨b, bListed, a, aListed, backward, ?_⟩
      rw [symmetric]
      exact greedy

def originalNoBeat13UnorderedPairRosterCheck (m : Nat) (r : Rows) : Bool :=
  let tips := originalNoBeatFastTips 13 r
  let up := upperMasks 13 r
  let down := lowerMasks 13 r
  (!originalNoBeatMinimaDegreeCached 13 m r || tips.length != 7) ||
  ((List.finRange 13).any (maskedBeat up down (fullMask 13)) || disconnectedRow 13 r) ||
  originalUnorderedPairCheck up down tips ||
  markedCoverFloorCached 12 4 originalNoBeat13LargeTargetRows r

theorem originalNoBeat13UnorderedPairRosterCheck_eq (m : Nat) (r : Rows) :
    originalNoBeat13UnorderedPairRosterCheck m r = originalNoBeat13RosterCheck m r := by
  simp only [originalNoBeat13UnorderedPairRosterCheck, originalNoBeat13RosterCheck,
    originalUnorderedPairCheck_eq]

def originalLargeTopSubtreeCheckUnorderedPair (m t i : Nat) (path : List (Nat × Nat)) (k : Nat) : Bool :=
  let base := (prefixes m t)[i]?.getD []
  let ctx := originalLargeTopStateAfter m t i path
  allCoverTopsEarly base.length ctx.available k ctx.covered fun rest =>
    originalNoBeat13UnorderedPairRosterCheck m (rowsFromLowerFast 13 (base ++ (ctx.labels ++ rest)))

theorem original_large_top_subtree_check_unordered_pair_eq
    (m t i : Nat) (path : List (Nat × Nat)) (k : Nat) :
    originalLargeTopSubtreeCheckUnorderedPair m t i path k = originalLargeTopSubtreeCheck m t i path k := by
  simp only [originalLargeTopSubtreeCheckUnorderedPair, originalNoBeat13UnorderedPairRosterCheck_eq,
    ← original_large_top_subtree_check_roster_eq, originalLargeTopSubtreeCheckRoster]

#print axioms originalUnorderedPairCheck_eq
#print axioms original_large_top_subtree_check_unordered_pair_eq

end FiniteTopology.WeakDeletionAddSixNoBeat

