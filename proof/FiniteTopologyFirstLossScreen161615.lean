module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label161615 : Rows := [3840, 3936, 4000, 4032, 4032, 3584, 3072, 3584, 0, 0, 0, 0]
def links161615 : List (Nat × Nat) := [(126, 3072), (190, 1536), (190, 2560), (190, 3072), (190, 3584)]

theorem reduced161615 : accepted label161615 links161615 = true := by decide +kernel
#print axioms reduced161615

end FiniteTopology.FirstLossMasks.Listed