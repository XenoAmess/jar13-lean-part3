module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label307278 : Rows := [3968, 4032, 4064, 4064, 4064, 2560, 3584, 3072, 0, 0, 0, 0]
def links307278 : List (Nat × Nat) := [(12, 3744), (20, 3744), (24, 3744), (28, 3744)]

theorem reduced307278 : accepted label307278 links307278 = true := by decide +kernel
#print axioms reduced307278

end FiniteTopology.FirstLossMasks.Listed