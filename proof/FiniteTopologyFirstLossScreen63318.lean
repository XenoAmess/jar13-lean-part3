module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label63318 : Rows := [3840, 3840, 3680, 4000, 4032, 2560, 3072, 3584, 0, 0, 0, 0]
def links63318 : List (Nat × Nat) := [(188, 2560), (220, 3072), (319, 0), (351, 0)]

theorem reduced63318 : accepted label63318 links63318 = true := by decide +kernel
#print axioms reduced63318

end FiniteTopology.FirstLossMasks.Listed