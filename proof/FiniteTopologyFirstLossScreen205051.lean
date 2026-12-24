module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label205051 : Rows := [3840, 4000, 4032, 4032, 4064, 3584, 3584, 3072, 0, 0, 0, 0]
def links205051 : List (Nat × Nat) := [(126, 1536), (126, 2560), (126, 3072), (126, 3584)]

theorem reduced205051 : accepted label205051 links205051 = true := by decide +kernel
#print axioms reduced205051

end FiniteTopology.FirstLossMasks.Listed