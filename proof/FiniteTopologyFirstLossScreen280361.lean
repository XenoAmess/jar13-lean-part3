module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label280361 : Rows := [3904, 3968, 4064, 4064, 4064, 2560, 3072, 3072, 0, 0, 0, 0]
def links280361 : List (Nat × Nat) := [(12, 3680), (12, 3744), (20, 3680), (20, 3744), (24, 3680), (24, 3744), (28, 3680), (28, 3744)]

theorem reduced280361 : accepted label280361 links280361 = true := by decide +kernel
#print axioms reduced280361

end FiniteTopology.FirstLossMasks.Listed