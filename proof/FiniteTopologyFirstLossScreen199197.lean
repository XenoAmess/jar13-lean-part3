module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label199197 : Rows := [3840, 3984, 4064, 4080, 3072, 2816, 3968, 3072, 0, 0, 0, 0]
def links199197 : List (Nat × Nat) := [(12, 4000), (94, 3072)]

theorem reduced199197 : accepted label199197 links199197 = true := by decide +kernel
#print axioms reduced199197

end FiniteTopology.FirstLossMasks.Listed