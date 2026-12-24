module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label105960 : Rows := [3840, 3840, 4080, 4080, 3776, 4032, 3584, 3584, 0, 0, 0, 0]
def links105960 : List (Nat × Nat) := [(383, 0), (447, 0)]

theorem reduced105960 : accepted label105960 links105960 = true := by decide +kernel
#print axioms reduced105960

end FiniteTopology.FirstLossMasks.Listed