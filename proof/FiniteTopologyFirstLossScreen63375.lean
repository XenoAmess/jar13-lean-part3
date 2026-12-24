module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label63375 : Rows := [3840, 3840, 3680, 4000, 4032, 2560, 3584, 3072, 0, 0, 0, 0]
def links63375 : List (Nat × Nat) := [(0, 4084), (124, 2560), (220, 3072), (319, 0), (351, 0)]

theorem reduced63375 : accepted label63375 links63375 = true := by decide +kernel
#print axioms reduced63375

end FiniteTopology.FirstLossMasks.Listed