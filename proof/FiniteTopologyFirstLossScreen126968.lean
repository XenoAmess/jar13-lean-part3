module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label126968 : Rows := [3840, 3872, 4000, 4032, 4032, 3072, 3840, 3584, 0, 0, 0, 0]
def links126968 : List (Nat × Nat) := [(190, 3072)]

theorem reduced126968 : accepted label126968 links126968 = true := by decide +kernel
#print axioms reduced126968

end FiniteTopology.FirstLossMasks.Listed