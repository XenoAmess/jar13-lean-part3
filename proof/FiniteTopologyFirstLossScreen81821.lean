module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label81821 : Rows := [3840, 3840, 4000, 4032, 4064, 1536, 2816, 3072, 0, 0, 0, 0]
def links81821 : List (Nat × Nat) := [(0, 4088), (20, 3744), (24, 4032)]

theorem reduced81821 : accepted label81821 links81821 = true := by decide +kernel
#print axioms reduced81821

end FiniteTopology.FirstLossMasks.Listed