module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label228381 : Rows := [3584, 4048, 4064, 4080, 3072, 3584, 3584, 3584, 0, 0, 0, 0]
def links228381 : List (Nat × Nat) := [(62, 3072)]

theorem reduced228381 : accepted label228381 links228381 = true := by decide +kernel
#print axioms reduced228381

end FiniteTopology.FirstLossMasks.Listed