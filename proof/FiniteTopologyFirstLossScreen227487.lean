module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label227487 : Rows := [3840, 4048, 4064, 4080, 3584, 3328, 3584, 3584, 0, 0, 0, 0]
def links227487 : List (Nat × Nat) := [(62, 3072)]

theorem reduced227487 : accepted label227487 links227487 = true := by decide +kernel
#print axioms reduced227487

end FiniteTopology.FirstLossMasks.Listed