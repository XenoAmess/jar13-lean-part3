module

public import FiniteTopologyR865OrdinaryEightObservedDepthCheck

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenEightTallBoundary

open WeakTwoThirteenEightDepthBanks WeakDeletionDepthOutcome

set_option maxHeartbeats 0
set_option maxRecDepth 45000

def fixedDepth_a3b5i1632_2 : List (List Nat × List (Fin 13)) := [([3, 15, 15, 15, 15, 23, 23, 31], [12]), ([3, 15, 15, 15, 23, 23, 23, 31], [12]), ([3, 15, 15, 23, 23, 23, 23, 31], [12]), ([3, 15, 23, 23, 23, 23, 23, 31], [12])]

theorem checkedFixedDepth_a3b5i1632_2 : fixedDepth_a3b5i1632_2.all (checkObserved 3 5) = true := by
  decide +kernel

#print axioms checkedFixedDepth_a3b5i1632_2

end FiniteTopology.WeakTwoThirteenEightTallBoundary
