module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label226146 : Rows := [3840, 4048, 4064, 4080, 3584, 3840, 3584, 3840, 0, 0, 0, 0]
def links226146 : List (Nat × Nat) := [(62, 1536), (62, 2560), (62, 3072), (62, 3584)]

theorem reduced226146 : accepted label226146 links226146 = true := by decide +kernel
#print axioms reduced226146

end FiniteTopology.FirstLossMasks.Listed