module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label176337 : Rows := [3840, 3968, 4000, 4032, 4064, 3584, 3584, 3072, 0, 0, 0, 0]
def links176337 : List (Nat × Nat) := [(124, 1536), (124, 2560), (124, 3072), (124, 3584)]

theorem reduced176337 : accepted label176337 links176337 = true := by decide +kernel
#print axioms reduced176337

end FiniteTopology.FirstLossMasks.Listed