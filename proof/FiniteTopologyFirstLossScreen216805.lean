module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label216805 : Rows := [3840, 4032, 4064, 4064, 4064, 1536, 2560, 3072, 0, 0, 0, 0]
def links216805 : List (Nat × Nat) := [(6, 3776), (10, 3776), (12, 3680), (12, 3744), (12, 3776), (14, 3776), (18, 3776), (20, 3680), (20, 3744), (20, 3776), (22, 3776), (24, 3680), (24, 3744), (24, 3776), (26, 3776), (28, 3680), (28, 3744), (28, 3776), (30, 3776)]

theorem reduced216805 : accepted label216805 links216805 = true := by decide +kernel
#print axioms reduced216805

end FiniteTopology.FirstLossMasks.Listed