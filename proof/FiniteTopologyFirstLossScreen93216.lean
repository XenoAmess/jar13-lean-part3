module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label93216 : Rows := [2816, 3840, 3776, 4064, 4064, 3584, 2560, 3072, 0, 0, 0, 0]
def links93216 : List (Nat × Nat) := [(0, 3969), (0, 4076), (0, 4084), (12, 3776), (20, 3776), (24, 3776), (28, 3776)]

theorem reduced93216 : accepted label93216 links93216 = true := by decide +kernel
#print axioms reduced93216

end FiniteTopology.FirstLossMasks.Listed