module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label63106 : Rows := [3584, 3840, 3936, 4000, 4032, 2560, 3072, 3584, 0, 0, 0, 0]
def links63106 : List (Nat × Nat) := [(188, 2560), (220, 3072)]

theorem reduced63106 : accepted label63106 links63106 = true := by decide +kernel
#print axioms reduced63106

end FiniteTopology.FirstLossMasks.Listed