module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label81666 : Rows := [2816, 3840, 4000, 4032, 4064, 3072, 3840, 3584, 0, 0, 0, 0]
def links81666 : List (Nat × Nat) := [(0, 3873), (124, 3072)]

theorem reduced81666 : accepted label81666 links81666 = true := by decide +kernel
#print axioms reduced81666

end FiniteTopology.FirstLossMasks.Listed