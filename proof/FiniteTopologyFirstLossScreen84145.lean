module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label84145 : Rows := [3584, 3840, 4000, 4032, 4064, 3584, 3584, 3072, 0, 0, 0, 0]
def links84145 : List (Nat × Nat) := [(124, 1536), (124, 2560), (124, 3072), (124, 3584)]

theorem reduced84145 : accepted label84145 links84145 = true := by decide +kernel
#print axioms reduced84145

end FiniteTopology.FirstLossMasks.Listed