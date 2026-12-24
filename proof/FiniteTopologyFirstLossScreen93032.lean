module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label93032 : Rows := [2560, 3584, 4032, 4064, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links93032 : List (Nat × Nat) := [(0, 3617)]

theorem reduced93032 : accepted label93032 links93032 = true := by decide +kernel
#print axioms reduced93032

end FiniteTopology.FirstLossMasks.Listed