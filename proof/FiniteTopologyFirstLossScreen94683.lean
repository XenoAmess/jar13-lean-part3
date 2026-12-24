module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label94683 : Rows := [3584, 3840, 3776, 3808, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links94683 : List (Nat × Nat) := [(314, 0), (350, 0), (414, 0)]

theorem reduced94683 : accepted label94683 links94683 = true := by decide +kernel
#print axioms reduced94683

end FiniteTopology.FirstLossMasks.Listed