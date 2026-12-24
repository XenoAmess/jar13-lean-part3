module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label231682 : Rows := [3840, 4064, 4080, 4080, 2304, 3584, 3840, 3840, 0, 0, 0, 0]
def links231682 : List (Nat × Nat) := [(12, 3888)]

theorem reduced231682 : accepted label231682 links231682 = true := by decide +kernel
#print axioms reduced231682

end FiniteTopology.FirstLossMasks.Listed