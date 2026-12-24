module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label151235 : Rows := [1792, 3904, 3968, 4064, 4064, 2560, 3072, 3072, 0, 0, 0, 0]
def links151235 : List (Nat × Nat) := [(0, 3873), (0, 3905), (0, 3969), (24, 3680), (24, 3744)]

theorem reduced151235 : accepted label151235 links151235 = true := by decide +kernel
#print axioms reduced151235

end FiniteTopology.FirstLossMasks.Listed