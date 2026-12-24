module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label81672 : Rows := [3328, 3840, 4000, 4032, 4064, 3072, 3840, 3584, 0, 0, 0, 0]
def links81672 : List (Nat × Nat) := [(124, 3072)]

theorem reduced81672 : accepted label81672 links81672 = true := by decide +kernel
#print axioms reduced81672

end FiniteTopology.FirstLossMasks.Listed