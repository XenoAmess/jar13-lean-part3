module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label225876 : Rows := [2816, 4032, 4080, 4080, 3776, 3776, 3072, 3072, 0, 0, 0, 0]
def links225876 : List (Nat × Nat) := [(0, 3905), (0, 3969)]

theorem reduced225876 : accepted label225876 links225876 = true := by decide +kernel
#print axioms reduced225876

end FiniteTopology.FirstLossMasks.Listed