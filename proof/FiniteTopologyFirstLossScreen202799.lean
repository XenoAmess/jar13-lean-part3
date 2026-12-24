module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label202799 : Rows := [3840, 4000, 4000, 4032, 4032, 2560, 3072, 3584, 0, 0, 0, 0]
def links202799 : List (Nat × Nat) := [(0, 3680)]

theorem reduced202799 : accepted label202799 links202799 = true := by decide +kernel
#print axioms reduced202799

end FiniteTopology.FirstLossMasks.Listed