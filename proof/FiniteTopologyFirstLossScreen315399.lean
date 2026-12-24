module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label315399 : Rows := [3776, 4064, 4064, 4064, 4064, 2560, 3072, 3072, 0, 0, 0, 0]
def links315399 : List (Nat × Nat) := [(6, 3680), (6, 3744), (10, 3680), (10, 3744), (12, 3680), (12, 3744), (14, 3680), (14, 3744), (18, 3680), (18, 3744), (20, 3680), (20, 3744), (22, 3680), (22, 3744), (24, 3680), (24, 3744), (26, 3680), (26, 3744), (28, 3680), (28, 3744), (30, 3680), (30, 3744)]

theorem reduced315399 : accepted label315399 links315399 = true := by decide +kernel
#print axioms reduced315399

end FiniteTopology.FirstLossMasks.Listed