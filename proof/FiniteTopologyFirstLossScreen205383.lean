module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label205383 : Rows := [3840, 4000, 3776, 4032, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links205383 : List (Nat × Nat) := [(0, 4070), (126, 3072)]

theorem reduced205383 : accepted label205383 links205383 = true := by decide +kernel
#print axioms reduced205383

end FiniteTopology.FirstLossMasks.Listed