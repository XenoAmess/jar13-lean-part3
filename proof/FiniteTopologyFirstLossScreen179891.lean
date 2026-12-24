module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label179891 : Rows := [3840, 3968, 4032, 4064, 4064, 3840, 2560, 3072, 0, 0, 0, 0]
def links179891 : List (Nat × Nat) := [(12, 3776), (20, 3776), (24, 3776), (28, 3776)]

theorem reduced179891 : accepted label179891 links179891 = true := by decide +kernel
#print axioms reduced179891

end FiniteTopology.FirstLossMasks.Listed