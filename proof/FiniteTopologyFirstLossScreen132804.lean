module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label132804 : Rows := [3584, 3872, 4032, 4032, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links132804 : List (Nat × Nat) := [(126, 1536), (126, 2560), (126, 3072), (126, 3584), (190, 1536), (190, 2560), (190, 3072), (190, 3584)]

theorem reduced132804 : accepted label132804 links132804 = true := by decide +kernel
#print axioms reduced132804

end FiniteTopology.FirstLossMasks.Listed