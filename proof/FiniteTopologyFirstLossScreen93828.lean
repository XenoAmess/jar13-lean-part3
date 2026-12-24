module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label93828 : Rows := [3840, 3840, 4032, 3808, 4064, 1536, 2560, 3072, 0, 0, 0, 0]
def links93828 : List (Nat × Nat) := [(0, 4076), (12, 3776), (20, 3776), (24, 3680), (24, 3744), (24, 3776), (28, 3776), (319, 0)]

theorem reduced93828 : accepted label93828 links93828 = true := by decide +kernel
#print axioms reduced93828

end FiniteTopology.FirstLossMasks.Listed