module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label225981 : Rows := [3840, 4048, 4064, 4080, 3328, 3584, 3840, 3840, 0, 0, 0, 0]
def links225981 : List (Nat × Nat) := [(62, 3072)]

theorem reduced225981 : accepted label225981 links225981 = true := by decide +kernel
#print axioms reduced225981

end FiniteTopology.FirstLossMasks.Listed