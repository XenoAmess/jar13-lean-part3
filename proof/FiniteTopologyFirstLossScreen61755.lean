module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label61755 : Rows := [3840, 3840, 3936, 4000, 4032, 2304, 3328, 3584, 0, 0, 0, 0]
def links61755 : List (Nat × Nat) := [(124, 2304), (220, 3072)]

theorem reduced61755 : accepted label61755 links61755 = true := by decide +kernel
#print axioms reduced61755

end FiniteTopology.FirstLossMasks.Listed