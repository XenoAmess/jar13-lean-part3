module

public import FiniteTopologyR865OrdinaryEightObservedDepthCheck

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenEightTallBoundary

open WeakTwoThirteenEightDepthBanks WeakDeletionDepthOutcome

set_option maxHeartbeats 0
set_option maxRecDepth 45000

def fixedDepth_a3b5i2688_0 : List (List Nat × List (Fin 13)) := [([6, 6, 15, 15, 15, 15, 23, 31], [0, 12]), ([6, 6, 15, 15, 15, 23, 23, 31], [0, 12]), ([6, 6, 15, 15, 23, 23, 23, 31], [0, 12]), ([6, 6, 15, 23, 23, 23, 23, 31], [0, 12])]

theorem checkedFixedDepth_a3b5i2688_0 : fixedDepth_a3b5i2688_0.all (checkObserved 3 5) = true := by
  decide +kernel

#print axioms checkedFixedDepth_a3b5i2688_0

end FiniteTopology.WeakTwoThirteenEightTallBoundary
