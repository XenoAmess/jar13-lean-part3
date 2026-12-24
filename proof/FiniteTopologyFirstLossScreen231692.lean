module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label231692 : Rows := [3840, 4064, 4080, 4080, 2816, 3072, 3840, 3840, 0, 0, 0, 0]
def links231692 : List (Nat × Nat) := [(12, 3888)]

theorem reduced231692 : accepted label231692 links231692 = true := by decide +kernel
#print axioms reduced231692

end FiniteTopology.FirstLossMasks.Listed