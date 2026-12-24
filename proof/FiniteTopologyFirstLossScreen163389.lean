module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label163389 : Rows := [3840, 3680, 4000, 4032, 4064, 3584, 3584, 3072, 0, 0, 0, 0]
def links163389 : List (Nat × Nat) := [(0, 4070), (0, 4074)]

theorem reduced163389 : accepted label163389 links163389 = true := by decide +kernel
#print axioms reduced163389

end FiniteTopology.FirstLossMasks.Listed