module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label163718 : Rows := [3840, 3936, 4000, 4032, 3808, 1536, 2560, 3072, 0, 0, 0, 0]
def links163718 : List (Nat × Nat) := [(0, 4082), (0, 4084), (0, 4088), (18, 3680), (20, 3744), (24, 3776)]

theorem reduced163718 : accepted label163718 links163718 = true := by decide +kernel
#print axioms reduced163718

end FiniteTopology.FirstLossMasks.Listed