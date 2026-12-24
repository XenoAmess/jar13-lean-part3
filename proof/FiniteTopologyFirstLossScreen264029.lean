module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label264029 : Rows := [3872, 4000, 4032, 4032, 4032, 3072, 3584, 3072, 0, 0, 0, 0]
def links264029 : List (Nat × Nat) := [(191, 3072)]

theorem reduced264029 : accepted label264029 links264029 = true := by decide +kernel
#print axioms reduced264029

end FiniteTopology.FirstLossMasks.Listed