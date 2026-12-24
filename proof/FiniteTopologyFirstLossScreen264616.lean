module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label264616 : Rows := [3872, 4000, 4032, 4032, 4064, 3072, 3584, 3072, 0, 0, 0, 0]
def links264616 : List (Nat × Nat) := [(127, 3072)]

theorem reduced264616 : accepted label264616 links264616 = true := by decide +kernel
#print axioms reduced264616

end FiniteTopology.FirstLossMasks.Listed