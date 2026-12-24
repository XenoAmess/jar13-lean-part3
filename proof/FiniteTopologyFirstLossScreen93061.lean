module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label93061 : Rows := [3584, 3584, 4032, 4064, 4064, 3584, 2560, 3072, 0, 0, 0, 0]
def links93061 : List (Nat × Nat) := [(12, 3776), (20, 3776), (24, 3776), (28, 3776)]

theorem reduced93061 : accepted label93061 links93061 = true := by decide +kernel
#print axioms reduced93061

end FiniteTopology.FirstLossMasks.Listed