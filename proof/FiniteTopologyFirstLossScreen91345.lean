module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label91345 : Rows := [1792, 3840, 4032, 4064, 4064, 3840, 2560, 3072, 0, 0, 0, 0]
def links91345 : List (Nat × Nat) := [(0, 3905), (0, 3969), (12, 3776), (20, 3776), (24, 3776), (28, 3776)]

theorem reduced91345 : accepted label91345 links91345 = true := by decide +kernel
#print axioms reduced91345

end FiniteTopology.FirstLossMasks.Listed