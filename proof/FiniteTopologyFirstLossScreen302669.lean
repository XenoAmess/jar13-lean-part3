module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label302669 : Rows := [3968, 3968, 4064, 4064, 4064, 1536, 2560, 3072, 0, 0, 0, 0]
def links302669 : List (Nat × Nat) := [(12, 3680), (12, 3744), (12, 3776), (20, 3680), (20, 3744), (20, 3776), (24, 3680), (24, 3744), (24, 3776), (28, 3680), (28, 3744), (28, 3776), (3327, 0)]

theorem reduced302669 : accepted label302669 links302669 = true := by decide +kernel
#print axioms reduced302669

end FiniteTopology.FirstLossMasks.Listed