module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label235417 : Rows := [3840, 4080, 4080, 4080, 2304, 3584, 3840, 3840, 0, 0, 0, 0]
def links235417 : List (Nat × Nat) := [(6, 3888), (10, 3888), (12, 3888), (14, 3888)]

theorem reduced235417 : accepted label235417 links235417 = true := by decide +kernel
#print axioms reduced235417

end FiniteTopology.FirstLossMasks.Listed