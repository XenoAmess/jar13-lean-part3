module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label214496 : Rows := [2816, 4032, 4032, 4064, 4064, 2560, 3072, 3584, 0, 0, 0, 0]
def links214496 : List (Nat × Nat) := [(0, 3905), (24, 3680), (1791, 0)]

theorem reduced214496 : accepted label214496 links214496 = true := by decide +kernel
#print axioms reduced214496

end FiniteTopology.FirstLossMasks.Listed