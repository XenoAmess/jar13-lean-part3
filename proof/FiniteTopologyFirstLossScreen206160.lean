module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label206160 : Rows := [3840, 4000, 4032, 4032, 3808, 3072, 3584, 3584, 0, 0, 0, 0]
def links206160 : List (Nat × Nat) := [(126, 3072), (319, 0)]

theorem reduced206160 : accepted label206160 links206160 = true := by decide +kernel
#print axioms reduced206160

end FiniteTopology.FirstLossMasks.Listed