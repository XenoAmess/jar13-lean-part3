module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label265324 : Rows := [3872, 4032, 4032, 4032, 4064, 3072, 3072, 3584, 0, 0, 0, 0]
def links265324 : List (Nat × Nat) := [(127, 3072), (191, 3072)]

theorem reduced265324 : accepted label265324 links265324 = true := by decide +kernel
#print axioms reduced265324

end FiniteTopology.FirstLossMasks.Listed