module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label77009 : Rows := [3840, 3840, 3968, 3808, 3808, 3072, 3584, 3584, 0, 0, 0, 0]
def links77009 : List (Nat × Nat) := [(0, 4076), (0, 4084), (415, 0)]

theorem reduced77009 : accepted label77009 links77009 = true := by decide +kernel
#print axioms reduced77009

end FiniteTopology.FirstLossMasks.Listed