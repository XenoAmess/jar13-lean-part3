module

public import FiniteTopologyR490ArchivedNoBeatStreamingPrefixes

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem original247_pruned_step (fuel : Nat) (picked choices : List Nat)
    (leaves : ∀ first ∈ choices, noBeatDirectPruned 12 2 7 7 [] [] fuel
      (picked ++ [first]) (choices.filter fun y => decide (first ≤ y)) = true) :
    noBeatDirectPruned 12 2 7 7 [] [] (fuel+1) picked choices = true := by
  rw [noBeatDirectPruned]
  split
  · rfl
  · exact List.all_eq_true.mpr leaves

#print axioms original247_pruned_step

end FiniteTopology.WeakDeletionAddSixNoBeat
