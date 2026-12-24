module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label92591 : Rows := [2816, 2816, 4032, 4064, 4064, 2560, 3072, 3584, 0, 0, 0, 0]
def links92591 : List (Nat × Nat) := [(0, 3905), (0, 3906), (24, 3680), (1791, 0)]

theorem reduced92591 : accepted label92591 links92591 = true := by decide +kernel
#print axioms reduced92591

end FiniteTopology.FirstLossMasks.Listed