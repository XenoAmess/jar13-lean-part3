module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label139987 : Rows := [3840, 3888, 4048, 4064, 2560, 3072, 3840, 3840, 0, 0, 0, 0]
def links139987 : List (Nat × Nat) := [(94, 2560), (110, 3072), (158, 2560), (174, 3072)]

theorem reduced139987 : accepted label139987 links139987 = true := by decide +kernel
#print axioms reduced139987

end FiniteTopology.FirstLossMasks.Listed