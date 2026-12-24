module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label193447 : Rows := [3840, 3984, 4064, 4080, 3072, 2816, 3840, 3072, 0, 0, 0, 0]
def links193447 : List (Nat × Nat) := [(12, 4000), (94, 3072)]

theorem reduced193447 : accepted label193447 links193447 = true := by decide +kernel
#print axioms reduced193447

end FiniteTopology.FirstLossMasks.Listed