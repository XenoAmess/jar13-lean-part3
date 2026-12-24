module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label86691 : Rows := [3840, 3840, 3744, 4032, 3808, 3584, 3072, 3584, 0, 0, 0, 0]
def links86691 : List (Nat × Nat) := [(0, 4076), (124, 3072), (347, 0), (383, 0), (415, 0)]

theorem reduced86691 : accepted label86691 links86691 = true := by decide +kernel
#print axioms reduced86691

end FiniteTopology.FirstLossMasks.Listed