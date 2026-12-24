module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label120376 : Rows := [3840, 3872, 3968, 4032, 4064, 3072, 3840, 3584, 0, 0, 0, 0]
def links120376 : List (Nat × Nat) := [(122, 3072), (190, 3072)]

theorem reduced120376 : accepted label120376 links120376 = true := by decide +kernel
#print axioms reduced120376

end FiniteTopology.FirstLossMasks.Listed