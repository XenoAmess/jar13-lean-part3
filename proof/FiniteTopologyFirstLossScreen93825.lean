module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label93825 : Rows := [3840, 3840, 4032, 3808, 4064, 3584, 2560, 3072, 0, 0, 0, 0]
def links93825 : List (Nat × Nat) := [(0, 4076), (12, 3776), (20, 3776), (24, 3776), (28, 3776), (319, 0)]

theorem reduced93825 : accepted label93825 links93825 = true := by decide +kernel
#print axioms reduced93825

end FiniteTopology.FirstLossMasks.Listed