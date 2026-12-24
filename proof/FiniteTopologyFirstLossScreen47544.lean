module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label47544 : Rows := [3584, 3840, 3872, 3776, 4064, 3584, 3584, 3584, 0, 0, 0, 0]
def links47544 : List (Nat × Nat) := [(124, 1536), (124, 2560), (124, 3072), (124, 3584), (188, 1536), (188, 2560), (188, 3072), (188, 3584), (350, 0), (414, 0)]

theorem reduced47544 : accepted label47544 links47544 = true := by decide +kernel
#print axioms reduced47544

end FiniteTopology.FirstLossMasks.Listed