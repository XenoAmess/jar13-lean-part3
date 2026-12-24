module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label163313 : Rows := [3840, 3936, 4000, 4032, 4064, 2560, 3072, 3584, 0, 0, 0, 0]
def links163313 : List (Nat × Nat) := [(18, 3680)]

theorem reduced163313 : accepted label163313 links163313 = true := by decide +kernel
#print axioms reduced163313

end FiniteTopology.FirstLossMasks.Listed