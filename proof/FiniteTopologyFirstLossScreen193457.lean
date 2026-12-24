module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label193457 : Rows := [3840, 3984, 4064, 4080, 3072, 2816, 2816, 3072, 0, 0, 0, 0]
def links193457 : List (Nat × Nat) := [(12, 4000), (12, 4032)]

theorem reduced193457 : accepted label193457 links193457 = true := by decide +kernel
#print axioms reduced193457

end FiniteTopology.FirstLossMasks.Listed