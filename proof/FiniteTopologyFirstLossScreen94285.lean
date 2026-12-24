module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label94285 : Rows := [3584, 3584, 4032, 3808, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links94285 : List (Nat × Nat) := [(316, 0)]

theorem reduced94285 : accepted label94285 links94285 = true := by decide +kernel
#print axioms reduced94285

end FiniteTopology.FirstLossMasks.Listed