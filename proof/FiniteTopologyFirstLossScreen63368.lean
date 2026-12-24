module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label63368 : Rows := [3840, 3840, 3680, 4000, 4032, 3584, 3584, 3072, 0, 0, 0, 0]
def links63368 : List (Nat × Nat) := [(0, 4076), (0, 4084), (124, 1536), (124, 2560), (124, 3072), (124, 3584), (188, 3072), (220, 3072), (319, 0), (351, 0)]

theorem reduced63368 : accepted label63368 links63368 = true := by decide +kernel
#print axioms reduced63368

end FiniteTopology.FirstLossMasks.Listed