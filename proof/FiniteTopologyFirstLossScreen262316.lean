module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label262316 : Rows := [3872, 3968, 4032, 4032, 4064, 3072, 3584, 3072, 0, 0, 0, 0]
def links262316 : List (Nat × Nat) := [(125, 3072), (191, 3072)]

theorem reduced262316 : accepted label262316 links262316 = true := by decide +kernel
#print axioms reduced262316

end FiniteTopology.FirstLossMasks.Listed