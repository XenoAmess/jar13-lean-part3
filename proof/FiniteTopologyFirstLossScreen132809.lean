module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label132809 : Rows := [3584, 3360, 4032, 4032, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links132809 : List (Nat × Nat) := [(126, 3072), (190, 3072), (767, 0)]

theorem reduced132809 : accepted label132809 links132809 = true := by decide +kernel
#print axioms reduced132809

end FiniteTopology.FirstLossMasks.Listed