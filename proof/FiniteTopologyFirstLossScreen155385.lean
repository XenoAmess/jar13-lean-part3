module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label155385 : Rows := [3840, 3904, 4000, 4032, 4064, 3584, 2560, 3072, 0, 0, 0, 0]
def links155385 : List (Nat × Nat) := [(24, 3776), (126, 2560)]

theorem reduced155385 : accepted label155385 links155385 = true := by decide +kernel
#print axioms reduced155385

end FiniteTopology.FirstLossMasks.Listed