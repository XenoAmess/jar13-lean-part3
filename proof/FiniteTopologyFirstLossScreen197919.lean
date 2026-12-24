module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label197919 : Rows := [3840, 3984, 4064, 4080, 3584, 3584, 3584, 3072, 0, 0, 0, 0]
def links197919 : List (Nat × Nat) := [(62, 1536), (62, 2560), (62, 3072), (62, 3584), (94, 1536), (94, 2560), (94, 3072), (94, 3584)]

theorem reduced197919 : accepted label197919 links197919 = true := by decide +kernel
#print axioms reduced197919

end FiniteTopology.FirstLossMasks.Listed