module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label228400 : Rows := [3840, 3792, 4064, 4080, 3072, 3584, 3584, 3584, 0, 0, 0, 0]
def links228400 : List (Nat × Nat) := [(62, 3072), (287, 0)]

theorem reduced228400 : accepted label228400 links228400 = true := by decide +kernel
#print axioms reduced228400

end FiniteTopology.FirstLossMasks.Listed