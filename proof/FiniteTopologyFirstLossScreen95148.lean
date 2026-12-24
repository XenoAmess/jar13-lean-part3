module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label95148 : Rows := [3840, 3840, 4032, 3808, 3808, 3584, 2560, 3072, 0, 0, 0, 0]
def links95148 : List (Nat × Nat) := [(0, 4076), (0, 4084), (12, 3776), (20, 3776), (24, 3776), (28, 3776), (351, 0), (415, 0)]

theorem reduced95148 : accepted label95148 links95148 = true := by decide +kernel
#print axioms reduced95148

end FiniteTopology.FirstLossMasks.Listed