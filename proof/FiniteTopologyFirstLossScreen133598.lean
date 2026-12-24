module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label133598 : Rows := [3840, 3872, 4032, 4032, 3808, 3584, 3584, 3584, 0, 0, 0, 0]
def links133598 : List (Nat × Nat) := [(0, 4082), (126, 1536), (126, 2560), (126, 3072), (126, 3584), (190, 1536), (190, 2560), (190, 3072), (190, 3584), (319, 0)]

theorem reduced133598 : accepted label133598 links133598 = true := by decide +kernel
#print axioms reduced133598

end FiniteTopology.FirstLossMasks.Listed