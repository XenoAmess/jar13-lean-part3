module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label205054 : Rows := [3840, 4000, 4032, 4032, 4064, 2560, 3584, 3072, 0, 0, 0, 0]
def links205054 : List (Nat × Nat) := [(18, 3744), (126, 2560)]

theorem reduced205054 : accepted label205054 links205054 = true := by decide +kernel
#print axioms reduced205054

end FiniteTopology.FirstLossMasks.Listed