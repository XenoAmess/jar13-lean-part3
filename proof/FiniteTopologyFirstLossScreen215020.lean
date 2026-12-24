module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label215020 : Rows := [3840, 3776, 4032, 3808, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links215020 : List (Nat × Nat) := [(317, 0)]

theorem reduced215020 : accepted label215020 links215020 = true := by decide +kernel
#print axioms reduced215020

end FiniteTopology.FirstLossMasks.Listed