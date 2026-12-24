module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label61463 : Rows := [3840, 3840, 3936, 4000, 4032, 2560, 3072, 3840, 0, 0, 0, 0]
def links61463 : List (Nat × Nat) := [(0, 4088), (188, 2560), (220, 3072)]

theorem reduced61463 : accepted label61463 links61463 = true := by decide +kernel
#print axioms reduced61463

end FiniteTopology.FirstLossMasks.Listed