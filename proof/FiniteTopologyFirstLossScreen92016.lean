module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label92016 : Rows := [3840, 3840, 3776, 4064, 4064, 3840, 2560, 3072, 0, 0, 0, 0]
def links92016 : List (Nat × Nat) := [(0, 4076), (0, 4084), (12, 3776), (20, 3776), (24, 3776), (28, 3776)]

theorem reduced92016 : accepted label92016 links92016 = true := by decide +kernel
#print axioms reduced92016

end FiniteTopology.FirstLossMasks.Listed