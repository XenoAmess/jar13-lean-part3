module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label50080 : Rows := [3840, 3840, 3872, 3776, 3808, 3584, 3584, 3584, 0, 0, 0, 0]
def links50080 : List (Nat × Nat) := [(0, 4084), (124, 1536), (124, 2560), (124, 3072), (124, 3584), (188, 1536), (188, 2560), (188, 3072), (188, 3584), (311, 0), (383, 0), (447, 0)]

theorem reduced50080 : accepted label50080 links50080 = true := by decide +kernel
#print axioms reduced50080

end FiniteTopology.FirstLossMasks.Listed