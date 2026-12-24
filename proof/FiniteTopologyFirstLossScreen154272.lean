module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label154272 : Rows := [3840, 3904, 4000, 4032, 4064, 3840, 3072, 3584, 0, 0, 0, 0]
def links154272 : List (Nat × Nat) := [(126, 3072)]

theorem reduced154272 : accepted label154272 links154272 = true := by decide +kernel
#print axioms reduced154272

end FiniteTopology.FirstLossMasks.Listed