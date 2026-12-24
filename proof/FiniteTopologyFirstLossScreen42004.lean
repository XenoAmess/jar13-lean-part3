module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label42004 : Rows := [3584, 3840, 3872, 4032, 4064, 3584, 3584, 3840, 0, 0, 0, 0]
def links42004 : List (Nat × Nat) := [(124, 1536), (124, 2560), (124, 3072), (124, 3584), (188, 1536), (188, 2560), (188, 3072), (188, 3584)]

theorem reduced42004 : accepted label42004 links42004 = true := by decide +kernel
#print axioms reduced42004

end FiniteTopology.FirstLossMasks.Listed