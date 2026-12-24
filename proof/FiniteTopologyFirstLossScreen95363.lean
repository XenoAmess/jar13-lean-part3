module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label95363 : Rows := [3584, 3840, 4032, 3808, 3808, 3584, 3584, 3584, 0, 0, 0, 0]
def links95363 : List (Nat × Nat) := [(350, 0), (414, 0)]

theorem reduced95363 : accepted label95363 links95363 = true := by decide +kernel
#print axioms reduced95363

end FiniteTopology.FirstLossMasks.Listed