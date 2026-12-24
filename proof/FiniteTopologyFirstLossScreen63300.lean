module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label63300 : Rows := [3840, 3840, 3680, 4000, 4032, 3072, 3584, 3584, 0, 0, 0, 0]
def links63300 : List (Nat × Nat) := [(0, 4084), (124, 3072), (188, 3072), (220, 1536), (220, 2560), (220, 3072), (220, 3584), (319, 0), (351, 0)]

theorem reduced63300 : accepted label63300 links63300 = true := by decide +kernel
#print axioms reduced63300

end FiniteTopology.FirstLossMasks.Listed