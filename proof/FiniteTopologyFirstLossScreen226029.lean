module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label226029 : Rows := [3840, 4048, 4064, 4080, 3328, 3840, 3584, 3840, 0, 0, 0, 0]
def links226029 : List (Nat × Nat) := [(62, 1280), (62, 2304), (62, 3072), (62, 3328)]

theorem reduced226029 : accepted label226029 links226029 = true := by decide +kernel
#print axioms reduced226029

end FiniteTopology.FirstLossMasks.Listed