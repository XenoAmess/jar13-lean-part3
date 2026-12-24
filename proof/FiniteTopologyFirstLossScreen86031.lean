module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label86031 : Rows := [3840, 3840, 4000, 4032, 3808, 3584, 3584, 3072, 0, 0, 0, 0]
def links86031 : List (Nat × Nat) := [(124, 1536), (124, 2560), (124, 3072), (124, 3584), (319, 0), (351, 0)]

theorem reduced86031 : accepted label86031 links86031 = true := by decide +kernel
#print axioms reduced86031

end FiniteTopology.FirstLossMasks.Listed