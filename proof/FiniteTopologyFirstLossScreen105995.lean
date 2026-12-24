module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label105995 : Rows := [3840, 3840, 4080, 4080, 3776, 4032, 3072, 3072, 0, 0, 0, 0]
def links105995 : List (Nat × Nat) := [(383, 0), (447, 0)]

theorem reduced105995 : accepted label105995 links105995 = true := by decide +kernel
#print axioms reduced105995

end FiniteTopology.FirstLossMasks.Listed