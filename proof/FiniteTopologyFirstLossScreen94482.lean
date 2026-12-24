module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label94482 : Rows := [3840, 3840, 3776, 3808, 4064, 3584, 2560, 3072, 0, 0, 0, 0]
def links94482 : List (Nat × Nat) := [(0, 3820), (0, 4084), (12, 3776), (20, 3776), (24, 3776), (28, 3776), (315, 0), (351, 0), (415, 0)]

theorem reduced94482 : accepted label94482 links94482 = true := by decide +kernel
#print axioms reduced94482

end FiniteTopology.FirstLossMasks.Listed