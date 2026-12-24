module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label226032 : Rows := [3840, 4048, 4064, 4080, 2304, 3840, 3584, 3840, 0, 0, 0, 0]
def links226032 : List (Nat × Nat) := [(10, 3920), (62, 2304)]

theorem reduced226032 : accepted label226032 links226032 = true := by decide +kernel
#print axioms reduced226032

end FiniteTopology.FirstLossMasks.Listed