module

public import FiniteTopologyR865OrdinaryEightObservedDepthA3B3
public import FiniteTopologyR865OrdinaryEightObservedDepthA3B5
public import FiniteTopologyR865OrdinaryEightObservedDepthA3B7
public import FiniteTopologyR865OrdinaryEightObservedDepthA3B15
public import FiniteTopologyR865OrdinaryEightObservedDepthA7B7

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenEightTallBoundary

open WeakTwoThirteenEightDepthBanks WeakDeletionDepthOutcome

set_option maxHeartbeats 0
set_option maxRecDepth 45000

theorem all_observed_no_beat_depth_checked (a b : Nat) (shape : (a,b) ∈ ThirteenNoBeatLayout.normalShapes) :
    (ThirteenNoBeatLayout.observed a b).all (checkObserved a b) = true := by
  simp only [ThirteenNoBeatLayout.normalShapes,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at shape
  rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact all_observed_checked_A3B3
  · exact all_observed_checked_A3B5
  · exact all_observed_checked_A3B7
  · exact all_observed_checked_A3B15
  · exact all_observed_checked_A7B7

#print axioms all_observed_no_beat_depth_checked

end FiniteTopology.WeakTwoThirteenEightTallBoundary
