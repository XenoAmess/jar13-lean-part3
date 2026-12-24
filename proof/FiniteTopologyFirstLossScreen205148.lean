module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label205148 : Rows := [3584, 4000, 4032, 4032, 4064, 3584, 3584, 3072, 0, 0, 0, 0]
def links205148 : List (Nat × Nat) := [(126, 1536), (126, 2560), (126, 3072), (126, 3584)]

theorem reduced205148 : accepted label205148 links205148 = true := by decide +kernel
#print axioms reduced205148

end FiniteTopology.FirstLossMasks.Listed