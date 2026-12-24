module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label152430 : Rows := [3840, 3904, 3968, 4064, 4064, 3968, 2816, 3072, 0, 0, 0, 0]
def links152430 : List (Nat × Nat) := [(24, 4032)]

theorem reduced152430 : accepted label152430 links152430 = true := by decide +kernel
#print axioms reduced152430

end FiniteTopology.FirstLossMasks.Listed