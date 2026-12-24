module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label200967 : Rows := [3840, 3984, 4064, 4080, 3072, 2560, 3712, 3072, 0, 0, 0, 0]
def links200967 : List (Nat × Nat) := [(12, 3744), (94, 3072)]

theorem reduced200967 : accepted label200967 links200967 = true := by decide +kernel
#print axioms reduced200967

end FiniteTopology.FirstLossMasks.Listed