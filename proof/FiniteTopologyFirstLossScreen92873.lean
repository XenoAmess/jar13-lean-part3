module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label92873 : Rows := [3584, 3840, 4032, 4064, 4064, 1536, 2560, 3072, 0, 0, 0, 0]
def links92873 : List (Nat × Nat) := [(12, 3776), (20, 3776), (24, 3680), (24, 3744), (24, 3776), (28, 3776)]

theorem reduced92873 : accepted label92873 links92873 = true := by decide +kernel
#print axioms reduced92873

end FiniteTopology.FirstLossMasks.Listed