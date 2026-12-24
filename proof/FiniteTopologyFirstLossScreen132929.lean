module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label132929 : Rows := [3584, 3616, 4032, 4032, 4064, 3072, 3584, 3584, 0, 0, 0, 0]
def links132929 : List (Nat × Nat) := [(126, 3072), (190, 3072), (318, 0)]

theorem reduced132929 : accepted label132929 links132929 = true := by decide +kernel
#print axioms reduced132929

end FiniteTopology.FirstLossMasks.Listed