module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label314400 : Rows := [4032, 4032, 4016, 4080, 3968, 3968, 3072, 3072, 0, 0, 0, 0]
def links314400 : List (Nat × Nat) := [(95, 3072), (111, 3072)]

theorem reduced314400 : accepted label314400 links314400 = true := by decide +kernel
#print axioms reduced314400

end FiniteTopology.FirstLossMasks.Listed