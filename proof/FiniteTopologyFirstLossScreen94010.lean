module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label94010 : Rows := [3584, 3328, 4032, 3808, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links94010 : List (Nat × Nat) := [(318, 0)]

theorem reduced94010 : accepted label94010 links94010 = true := by decide +kernel
#print axioms reduced94010

end FiniteTopology.FirstLossMasks.Listed