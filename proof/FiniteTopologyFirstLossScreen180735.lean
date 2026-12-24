module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label180735 : Rows := [2816, 3968, 4032, 4064, 4064, 2560, 3584, 3072, 0, 0, 0, 0]
def links180735 : List (Nat × Nat) := [(0, 3969), (24, 3744)]

theorem reduced180735 : accepted label180735 links180735 = true := by decide +kernel
#print axioms reduced180735

end FiniteTopology.FirstLossMasks.Listed