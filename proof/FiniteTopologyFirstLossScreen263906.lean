module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label263906 : Rows := [3872, 4000, 4032, 4032, 4032, 2304, 3584, 3072, 0, 0, 0, 0]
def links263906 : List (Nat × Nat) := [(0, 3936)]

theorem reduced263906 : accepted label263906 links263906 = true := by decide +kernel
#print axioms reduced263906

end FiniteTopology.FirstLossMasks.Listed