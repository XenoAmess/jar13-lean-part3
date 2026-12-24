module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label93740 : Rows := [2304, 3840, 4032, 3808, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links93740 : List (Nat × Nat) := [(0, 3873), (0, 3905), (0, 3969), (0, 4073), (319, 0)]

theorem reduced93740 : accepted label93740 links93740 = true := by decide +kernel
#print axioms reduced93740

end FiniteTopology.FirstLossMasks.Listed