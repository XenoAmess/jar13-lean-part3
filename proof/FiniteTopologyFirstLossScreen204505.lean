module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label204505 : Rows := [3584, 4000, 4032, 4032, 4064, 3840, 3584, 3584, 0, 0, 0, 0]
def links204505 : List (Nat × Nat) := [(126, 1536), (126, 2560), (126, 3072), (126, 3584)]

theorem reduced204505 : accepted label204505 links204505 = true := by decide +kernel
#print axioms reduced204505

end FiniteTopology.FirstLossMasks.Listed