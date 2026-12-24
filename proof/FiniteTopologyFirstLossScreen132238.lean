module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label132238 : Rows := [3584, 3872, 4032, 4032, 4064, 3328, 3584, 3584, 0, 0, 0, 0]
def links132238 : List (Nat × Nat) := [(126, 3072), (190, 3072)]

theorem reduced132238 : accepted label132238 links132238 = true := by decide +kernel
#print axioms reduced132238

end FiniteTopology.FirstLossMasks.Listed