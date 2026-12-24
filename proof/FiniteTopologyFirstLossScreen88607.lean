module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label88607 : Rows := [3840, 3840, 4000, 4032, 3808, 3584, 3712, 3072, 0, 0, 0, 0]
def links88607 : List (Nat × Nat) := [(0, 4088), (124, 1536), (124, 2560), (124, 3072), (124, 3584), (319, 0), (351, 0)]

theorem reduced88607 : accepted label88607 links88607 = true := by decide +kernel
#print axioms reduced88607

end FiniteTopology.FirstLossMasks.Listed