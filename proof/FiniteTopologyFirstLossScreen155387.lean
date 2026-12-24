module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label155387 : Rows := [3840, 3904, 4000, 4032, 4064, 1536, 2560, 3072, 0, 0, 0, 0]
def links155387 : List (Nat × Nat) := [(20, 3744), (24, 3776)]

theorem reduced155387 : accepted label155387 links155387 = true := by decide +kernel
#print axioms reduced155387

end FiniteTopology.FirstLossMasks.Listed