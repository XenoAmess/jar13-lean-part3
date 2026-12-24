module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label63230 : Rows := [3584, 3584, 3936, 4000, 4032, 3584, 3584, 3584, 0, 0, 0, 0]
def links63230 : List (Nat × Nat) := [(124, 1536), (124, 2560), (124, 3072), (124, 3584), (188, 1536), (188, 2560), (188, 3072), (188, 3584), (220, 1536), (220, 2560), (220, 3072), (220, 3584)]

theorem reduced63230 : accepted label63230 links63230 = true := by decide +kernel
#print axioms reduced63230

end FiniteTopology.FirstLossMasks.Listed