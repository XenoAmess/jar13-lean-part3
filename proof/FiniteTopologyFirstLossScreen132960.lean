module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label132960 : Rows := [3840, 3872, 3776, 4032, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links132960 : List (Nat × Nat) := [(126, 1536), (126, 2560), (126, 3072), (126, 3584), (190, 1536), (190, 2560), (190, 3072), (190, 3584)]

theorem reduced132960 : accepted label132960 links132960 = true := by decide +kernel
#print axioms reduced132960

end FiniteTopology.FirstLossMasks.Listed