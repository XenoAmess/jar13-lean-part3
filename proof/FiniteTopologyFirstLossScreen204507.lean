module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label204507 : Rows := [3584, 4000, 4032, 4032, 4064, 3328, 3584, 3584, 0, 0, 0, 0]
def links204507 : List (Nat × Nat) := [(126, 3072)]

theorem reduced204507 : accepted label204507 links204507 = true := by decide +kernel
#print axioms reduced204507

end FiniteTopology.FirstLossMasks.Listed