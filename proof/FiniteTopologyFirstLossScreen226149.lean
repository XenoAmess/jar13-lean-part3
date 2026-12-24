module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label226149 : Rows := [3840, 4048, 4064, 4080, 3072, 3840, 3584, 3840, 0, 0, 0, 0]
def links226149 : List (Nat × Nat) := [(62, 3072)]

theorem reduced226149 : accepted label226149 links226149 = true := by decide +kernel
#print axioms reduced226149

end FiniteTopology.FirstLossMasks.Listed