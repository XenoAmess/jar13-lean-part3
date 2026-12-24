module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label94009 : Rows := [3072, 3840, 4032, 3808, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links94009 : List (Nat × Nat) := [(318, 0)]

theorem reduced94009 : accepted label94009 links94009 = true := by decide +kernel
#print axioms reduced94009

end FiniteTopology.FirstLossMasks.Listed