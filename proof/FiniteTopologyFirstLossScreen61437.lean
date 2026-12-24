module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label61437 : Rows := [3328, 3840, 3936, 4000, 4032, 3584, 3584, 3840, 0, 0, 0, 0]
def links61437 : List (Nat × Nat) := [(0, 4088), (124, 1536), (124, 2560), (124, 3072), (124, 3584), (188, 1536), (188, 2560), (188, 3072), (188, 3584), (220, 1536), (220, 2560), (220, 3072), (220, 3584)]

theorem reduced61437 : accepted label61437 links61437 = true := by decide +kernel
#print axioms reduced61437

end FiniteTopology.FirstLossMasks.Listed