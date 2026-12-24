module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label313305 : Rows := [3744, 4032, 4064, 4064, 4064, 3584, 3072, 3584, 0, 0, 0, 0]
def links313305 : List (Nat × Nat) := [(0, 4067)]

theorem reduced313305 : accepted label313305 links313305 = true := by decide +kernel
#print axioms reduced313305

end FiniteTopology.FirstLossMasks.Listed