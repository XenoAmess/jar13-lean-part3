module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label138266 : Rows := [1792, 3888, 4032, 4080, 2304, 2304, 3584, 3584, 0, 0, 0, 0]
def links138266 : List (Nat × Nat) := [(0, 3857), (0, 3873)]

theorem reduced138266 : accepted label138266 links138266 = true := by decide +kernel
#print axioms reduced138266

end FiniteTopology.FirstLossMasks.Listed