module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label83884 : Rows := [2816, 3840, 4000, 4032, 4064, 2560, 3072, 3584, 0, 0, 0, 0]
def links83884 : List (Nat × Nat) := [(0, 3905)]

theorem reduced83884 : accepted label83884 links83884 = true := by decide +kernel
#print axioms reduced83884

end FiniteTopology.FirstLossMasks.Listed