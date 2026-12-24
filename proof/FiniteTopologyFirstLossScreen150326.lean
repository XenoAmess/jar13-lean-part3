module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label150326 : Rows := [2816, 3904, 3968, 4064, 4064, 3840, 768, 3072, 0, 0, 0, 0]
def links150326 : List (Nat × Nat) := [(0, 3969)]

theorem reduced150326 : accepted label150326 links150326 = true := by decide +kernel
#print axioms reduced150326

end FiniteTopology.FirstLossMasks.Listed