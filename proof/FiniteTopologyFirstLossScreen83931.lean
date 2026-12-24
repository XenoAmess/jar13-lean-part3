module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label83931 : Rows := [1792, 3840, 4000, 4032, 4064, 1536, 2560, 3072, 0, 0, 0, 0]
def links83931 : List (Nat × Nat) := [(0, 3905), (0, 3969), (20, 3744), (24, 3776)]

theorem reduced83931 : accepted label83931 links83931 = true := by decide +kernel
#print axioms reduced83931

end FiniteTopology.FirstLossMasks.Listed