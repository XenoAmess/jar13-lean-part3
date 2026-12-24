module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label205311 : Rows := [3584, 3744, 4032, 4032, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links205311 : List (Nat × Nat) := [(0, 4070), (0, 4074), (126, 1536), (126, 2560), (126, 3072), (126, 3584), (318, 0)]

theorem reduced205311 : accepted label205311 links205311 = true := by decide +kernel
#print axioms reduced205311

end FiniteTopology.FirstLossMasks.Listed