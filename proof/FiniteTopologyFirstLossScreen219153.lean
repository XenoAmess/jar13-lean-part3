module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label219153 : Rows := [3840, 4032, 4080, 4080, 2304, 3840, 3584, 3584, 0, 0, 0, 0]
def links219153 : List (Nat × Nat) := [(12, 3920), (12, 3984)]

theorem reduced219153 : accepted label219153 links219153 = true := by decide +kernel
#print axioms reduced219153

end FiniteTopology.FirstLossMasks.Listed