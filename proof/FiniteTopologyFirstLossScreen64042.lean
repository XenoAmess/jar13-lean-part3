module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label64042 : Rows := [3840, 3840, 3680, 3744, 4032, 3584, 3584, 3584, 0, 0, 0, 0]
def links64042 : List (Nat × Nat) := [(0, 3820), (0, 4084), (0, 4088), (124, 1536), (124, 2560), (124, 3072), (124, 3584), (188, 1536), (188, 2560), (188, 3072), (188, 3584), (220, 1536), (220, 2560), (220, 3072), (220, 3584), (343, 0), (383, 0), (411, 0), (447, 0), (479, 0)]

theorem reduced64042 : accepted label64042 links64042 = true := by decide +kernel
#print axioms reduced64042

end FiniteTopology.FirstLossMasks.Listed