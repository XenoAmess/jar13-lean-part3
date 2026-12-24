module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label143667 : Rows := [3840, 3888, 4048, 4064, 2560, 3072, 3584, 3584, 0, 0, 0, 0]
def links143667 : List (Nat × Nat) := [(94, 2560), (110, 3072), (158, 2560), (174, 3072)]

theorem reduced143667 : accepted label143667 links143667 = true := by decide +kernel
#print axioms reduced143667

end FiniteTopology.FirstLossMasks.Listed