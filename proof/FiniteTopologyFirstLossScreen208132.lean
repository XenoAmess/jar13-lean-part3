module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label208132 : Rows := [3840, 4000, 4032, 4064, 4064, 1536, 2560, 3072, 0, 0, 0, 0]
def links208132 : List (Nat × Nat) := [(10, 3744), (12, 3776), (18, 3744), (20, 3776), (24, 3680), (24, 3744), (24, 3776), (26, 3744), (28, 3776)]

theorem reduced208132 : accepted label208132 links208132 = true := by decide +kernel
#print axioms reduced208132

end FiniteTopology.FirstLossMasks.Listed