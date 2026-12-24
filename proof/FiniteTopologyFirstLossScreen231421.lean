module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label231421 : Rows := [1792, 4064, 4064, 4064, 4064, 1536, 2560, 3072, 0, 0, 0, 0]
def links231421 : List (Nat × Nat) := [(0, 3905), (0, 3969), (6, 3680), (6, 3744), (6, 3776), (10, 3680), (10, 3744), (10, 3776), (12, 3680), (12, 3744), (12, 3776), (14, 3680), (14, 3744), (14, 3776), (18, 3680), (18, 3744), (18, 3776), (20, 3680), (20, 3744), (20, 3776), (22, 3680), (22, 3744), (22, 3776), (24, 3680), (24, 3744), (24, 3776), (26, 3680), (26, 3744), (26, 3776), (28, 3680), (28, 3744), (28, 3776), (30, 3680), (30, 3744), (30, 3776), (2815, 0), (3327, 0)]

theorem reduced231421 : accepted label231421 links231421 = true := by decide +kernel
#print axioms reduced231421

end FiniteTopology.FirstLossMasks.Listed