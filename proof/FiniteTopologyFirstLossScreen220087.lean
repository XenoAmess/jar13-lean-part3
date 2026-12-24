module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label220087 : Rows := [3840, 4032, 4080, 4080, 3584, 2304, 3584, 3584, 0, 0, 0, 0]
def links220087 : List (Nat × Nat) := [(12, 3888), (12, 3936), (12, 4000)]

theorem reduced220087 : accepted label220087 links220087 = true := by decide +kernel
#print axioms reduced220087

end FiniteTopology.FirstLossMasks.Listed