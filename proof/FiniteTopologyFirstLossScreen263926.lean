module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label263926 : Rows := [3872, 4000, 3776, 4032, 4032, 2304, 3584, 3584, 0, 0, 0, 0]
def links263926 : List (Nat × Nat) := [(0, 3936), (0, 4068), (0, 4070)]

theorem reduced263926 : accepted label263926 links263926 = true := by decide +kernel
#print axioms reduced263926

end FiniteTopology.FirstLossMasks.Listed