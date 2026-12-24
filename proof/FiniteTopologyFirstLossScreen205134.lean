module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label205134 : Rows := [3584, 4000, 4032, 4032, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links205134 : List (Nat × Nat) := [(126, 1536), (126, 2560), (126, 3072), (126, 3584)]

theorem reduced205134 : accepted label205134 links205134 = true := by decide +kernel
#print axioms reduced205134

end FiniteTopology.FirstLossMasks.Listed