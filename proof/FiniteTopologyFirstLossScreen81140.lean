module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label81140 : Rows := [3840, 3840, 4000, 4032, 4064, 768, 3328, 3584, 0, 0, 0, 0]
def links81140 : List (Nat × Nat) := [(0, 4084), (20, 4000)]

theorem reduced81140 : accepted label81140 links81140 = true := by decide +kernel
#print axioms reduced81140

end FiniteTopology.FirstLossMasks.Listed