module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label223128 : Rows := [3840, 3520, 4080, 4080, 3584, 3712, 3072, 3072, 0, 0, 0, 0]
def links223128 : List (Nat × Nat) := [(0, 4066), (703, 0)]

theorem reduced223128 : accepted label223128 links223128 = true := by decide +kernel
#print axioms reduced223128

end FiniteTopology.FirstLossMasks.Listed