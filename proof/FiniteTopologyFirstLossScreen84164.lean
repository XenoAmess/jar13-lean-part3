module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label84164 : Rows := [3584, 3840, 4000, 4032, 4064, 1536, 2560, 3072, 0, 0, 0, 0]
def links84164 : List (Nat × Nat) := [(20, 3744), (24, 3776)]

theorem reduced84164 : accepted label84164 links84164 = true := by decide +kernel
#print axioms reduced84164

end FiniteTopology.FirstLossMasks.Listed