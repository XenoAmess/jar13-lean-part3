module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label304908 : Rows := [3968, 4000, 4032, 4032, 4064, 3072, 3584, 3072, 0, 0, 0, 0]
def links304908 : List (Nat × Nat) := [(126, 3072)]

theorem reduced304908 : accepted label304908 links304908 = true := by decide +kernel
#print axioms reduced304908

end FiniteTopology.FirstLossMasks.Listed