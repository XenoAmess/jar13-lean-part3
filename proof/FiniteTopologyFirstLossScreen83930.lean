module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label83930 : Rows := [3840, 3840, 4000, 4032, 4064, 1536, 2560, 3072, 0, 0, 0, 0]
def links83930 : List (Nat × Nat) := [(20, 3744), (24, 3776)]

theorem reduced83930 : accepted label83930 links83930 = true := by decide +kernel
#print axioms reduced83930

end FiniteTopology.FirstLossMasks.Listed