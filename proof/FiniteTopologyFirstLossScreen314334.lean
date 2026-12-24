module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label314334 : Rows := [4032, 4032, 4016, 4080, 3840, 3840, 3072, 3072, 0, 0, 0, 0]
def links314334 : List (Nat × Nat) := [(95, 3072), (111, 3072)]

theorem reduced314334 : accepted label314334 links314334 = true := by decide +kernel
#print axioms reduced314334

end FiniteTopology.FirstLossMasks.Listed