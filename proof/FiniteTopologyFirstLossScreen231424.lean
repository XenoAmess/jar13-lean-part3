module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label231424 : Rows := [1792, 4064, 4064, 4064, 4064, 2560, 2560, 3072, 0, 0, 0, 0]
def links231424 : List (Nat × Nat) := [(0, 3873), (0, 3905), (0, 3969), (6, 3744), (6, 3776), (10, 3744), (10, 3776), (12, 3744), (12, 3776), (14, 3744), (14, 3776), (18, 3744), (18, 3776), (20, 3744), (20, 3776), (22, 3744), (22, 3776), (24, 3744), (24, 3776), (26, 3744), (26, 3776), (28, 3744), (28, 3776), (30, 3744), (30, 3776), (3327, 0)]

theorem reduced231424 : accepted label231424 links231424 = true := by decide +kernel
#print axioms reduced231424

end FiniteTopology.FirstLossMasks.Listed