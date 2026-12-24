module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label233285 : Rows := [3840, 4064, 3824, 4080, 3584, 3584, 3584, 3584, 0, 0, 0, 0]
def links233285 : List (Nat × Nat) := [(287, 0)]

theorem reduced233285 : accepted label233285 links233285 = true := by decide +kernel
#print axioms reduced233285

end FiniteTopology.FirstLossMasks.Listed