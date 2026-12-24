module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label226002 : Rows := [3840, 4048, 4064, 4080, 3072, 3584, 3840, 3840, 0, 0, 0, 0]
def links226002 : List (Nat × Nat) := [(62, 3072)]

theorem reduced226002 : accepted label226002 links226002 = true := by decide +kernel
#print axioms reduced226002

end FiniteTopology.FirstLossMasks.Listed