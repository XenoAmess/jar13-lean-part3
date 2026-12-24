module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label268273 : Rows := [3888, 3888, 4032, 4032, 2560, 3072, 3840, 3840, 0, 0, 0, 0]
def links268273 : List (Nat × Nat) := [(3, 3632)]

theorem reduced268273 : accepted label268273 links268273 = true := by decide +kernel
#print axioms reduced268273

end FiniteTopology.FirstLossMasks.Listed