module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label180737 : Rows := [3840, 3968, 4032, 4064, 4064, 3584, 2560, 3072, 0, 0, 0, 0]
def links180737 : List (Nat × Nat) := [(12, 3776), (20, 3776), (24, 3776), (28, 3776)]

theorem reduced180737 : accepted label180737 links180737 = true := by decide +kernel
#print axioms reduced180737

end FiniteTopology.FirstLossMasks.Listed