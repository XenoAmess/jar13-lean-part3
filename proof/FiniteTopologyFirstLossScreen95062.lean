module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label95062 : Rows := [3328, 3840, 4032, 3808, 3808, 3584, 3584, 3584, 0, 0, 0, 0]
def links95062 : List (Nat × Nat) := [(351, 0), (415, 0)]

theorem reduced95062 : accepted label95062 links95062 = true := by decide +kernel
#print axioms reduced95062

end FiniteTopology.FirstLossMasks.Listed