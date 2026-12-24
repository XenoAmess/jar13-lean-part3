module

public import FiniteTopologyR865OriginalNoBeat13EarlyCoverGate

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat

open R490FloorChecks R490FloorChecks.CoverGate WeakDeletionLevelLayouts

def originalLargeTopSubtreeCheckEarly (m t i : Nat)
    (path : List (Nat × Nat)) (k : Nat) : Bool :=
  let base := (prefixes m t)[i]?.getD []
  let ctx := originalLargeTopStateAfter m t i path
  allCoverTopsEarly base.length ctx.available k ctx.covered fun rest =>
    noBeatCheckFast 12 m 7 7 [] originalNoBeat13LargeTargetRows
      (rowsFromLowerFast 13 (base ++ (ctx.labels ++ rest)))

theorem original_large_top_subtree_check_early_eq
    (m t i : Nat) (path : List (Nat × Nat)) (k : Nat) :
    originalLargeTopSubtreeCheckEarly m t i path k = originalLargeTopSubtreeCheck m t i path k := by
  simp only [originalLargeTopSubtreeCheckEarly, allCoverTopsEarly_eq,
    originalLargeTopSubtreeCheck, originalLargeTopStateCheck]

#print axioms original_large_top_subtree_check_early_eq

end FiniteTopology.WeakDeletionAddSixNoBeat
