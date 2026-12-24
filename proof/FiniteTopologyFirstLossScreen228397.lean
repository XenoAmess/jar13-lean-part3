module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label228397 : Rows := [3840, 3792, 4064, 4080, 3584, 3584, 3584, 3584, 0, 0, 0, 0]
def links228397 : List (Nat × Nat) := [(62, 1536), (62, 2560), (62, 3072), (62, 3584), (287, 0)]

theorem reduced228397 : accepted label228397 links228397 = true := by decide +kernel
#print axioms reduced228397

end FiniteTopology.FirstLossMasks.Listed