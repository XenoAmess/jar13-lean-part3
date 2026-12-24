module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label81997 : Rows := [3584, 3840, 4000, 4032, 4064, 3072, 3840, 3584, 0, 0, 0, 0]
def links81997 : List (Nat × Nat) := [(124, 3072)]

theorem reduced81997 : accepted label81997 links81997 = true := by decide +kernel
#print axioms reduced81997

end FiniteTopology.FirstLossMasks.Listed