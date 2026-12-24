module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label301004 : Rows := [3968, 3968, 4000, 4032, 4064, 3584, 3584, 3072, 0, 0, 0, 0]
def links301004 : List (Nat × Nat) := [(124, 1536), (124, 2560), (124, 3072), (124, 3584)]

theorem reduced301004 : accepted label301004 links301004 = true := by decide +kernel
#print axioms reduced301004

end FiniteTopology.FirstLossMasks.Listed