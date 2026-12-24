module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label224886 : Rows := [3840, 3520, 4080, 4080, 3648, 3712, 3072, 3072, 0, 0, 0, 0]
def links224886 : List (Nat × Nat) := [(0, 4050), (0, 4066), (639, 0), (703, 0)]

theorem reduced224886 : accepted label224886 links224886 = true := by decide +kernel
#print axioms reduced224886

end FiniteTopology.FirstLossMasks.Listed