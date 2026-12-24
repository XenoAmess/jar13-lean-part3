module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label72567 : Rows := [3328, 3840, 3968, 4064, 4064, 3584, 2304, 3584, 0, 0, 0, 0]
def links72567 : List (Nat × Nat) := [(24, 3936), (24, 4032)]

theorem reduced72567 : accepted label72567 links72567 = true := by decide +kernel
#print axioms reduced72567

end FiniteTopology.FirstLossMasks.Listed