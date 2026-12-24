module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label205380 : Rows := [3840, 4000, 3776, 4032, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links205380 : List (Nat × Nat) := [(0, 4070), (126, 1536), (126, 2560), (126, 3072), (126, 3584)]

theorem reduced205380 : accepted label205380 links205380 = true := by decide +kernel
#print axioms reduced205380

end FiniteTopology.FirstLossMasks.Listed