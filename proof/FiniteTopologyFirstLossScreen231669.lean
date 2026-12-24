module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label231669 : Rows := [2816, 4064, 4080, 4080, 3072, 3840, 3840, 3840, 0, 0, 0, 0]
def links231669 : List (Nat × Nat) := [(0, 3857)]

theorem reduced231669 : accepted label231669 links231669 = true := by decide +kernel
#print axioms reduced231669

end FiniteTopology.FirstLossMasks.Listed