module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label312427 : Rows := [4000, 4032, 4032, 4032, 4064, 3072, 3584, 3072, 0, 0, 0, 0]
def links312427 : List (Nat × Nat) := [(127, 3072)]

theorem reduced312427 : accepted label312427 links312427 = true := by decide +kernel
#print axioms reduced312427

end FiniteTopology.FirstLossMasks.Listed