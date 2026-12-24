module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label143692 : Rows := [3840, 3888, 4048, 4064, 2560, 2560, 3072, 3584, 0, 0, 0, 0]
def links143692 : List (Nat × Nat) := [(62, 2560), (158, 2560), (174, 2560)]

theorem reduced143692 : accepted label143692 links143692 = true := by decide +kernel
#print axioms reduced143692

end FiniteTopology.FirstLossMasks.Listed