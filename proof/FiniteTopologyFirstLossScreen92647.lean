module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label92647 : Rows := [2816, 3840, 4032, 4064, 4064, 1536, 2560, 3072, 0, 0, 0, 0]
def links92647 : List (Nat × Nat) := [(0, 3873), (0, 3969), (12, 3776), (20, 3776), (24, 3680), (24, 3744), (24, 3776), (28, 3776)]

theorem reduced92647 : accepted label92647 links92647 = true := by decide +kernel
#print axioms reduced92647

end FiniteTopology.FirstLossMasks.Listed