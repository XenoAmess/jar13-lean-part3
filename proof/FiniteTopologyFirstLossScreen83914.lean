module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label83914 : Rows := [2816, 3840, 4000, 4032, 4064, 3584, 3584, 3072, 0, 0, 0, 0]
def links83914 : List (Nat × Nat) := [(0, 3969), (124, 1536), (124, 2560), (124, 3072), (124, 3584)]

theorem reduced83914 : accepted label83914 links83914 = true := by decide +kernel
#print axioms reduced83914

end FiniteTopology.FirstLossMasks.Listed