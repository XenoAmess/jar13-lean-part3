module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label155739 : Rows := [3840, 3904, 3744, 4032, 4064, 3584, 3072, 3584, 0, 0, 0, 0]
def links155739 : List (Nat × Nat) := [(0, 4076), (126, 3072), (319, 0)]

theorem reduced155739 : accepted label155739 links155739 = true := by decide +kernel
#print axioms reduced155739

end FiniteTopology.FirstLossMasks.Listed