module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label233567 : Rows := [2816, 4064, 4080, 4080, 3968, 3840, 3840, 3072, 0, 0, 0, 0]
def links233567 : List (Nat × Nat) := [(0, 3969)]

theorem reduced233567 : accepted label233567 links233567 = true := by decide +kernel
#print axioms reduced233567

end FiniteTopology.FirstLossMasks.Listed