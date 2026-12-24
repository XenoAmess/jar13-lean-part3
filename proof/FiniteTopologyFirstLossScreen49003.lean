module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label49003 : Rows := [3584, 3840, 3872, 4032, 3808, 3584, 3584, 3584, 0, 0, 0, 0]
def links49003 : List (Nat × Nat) := [(0, 4084), (124, 1536), (124, 2560), (124, 3072), (124, 3584), (188, 1536), (188, 2560), (188, 3072), (188, 3584), (318, 0), (350, 0), (414, 0)]

theorem reduced49003 : accepted label49003 links49003 = true := by decide +kernel
#print axioms reduced49003

end FiniteTopology.FirstLossMasks.Listed