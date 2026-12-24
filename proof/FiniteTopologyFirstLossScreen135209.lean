module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label135209 : Rows := [3840, 3872, 4032, 4064, 4064, 1536, 2560, 3072, 0, 0, 0, 0]
def links135209 : List (Nat × Nat) := [(12, 3776), (20, 3776), (24, 3680), (24, 3744), (24, 3776), (28, 3776)]

theorem reduced135209 : accepted label135209 links135209 = true := by decide +kernel
#print axioms reduced135209

end FiniteTopology.FirstLossMasks.Listed