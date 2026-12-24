module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label83923 : Rows := [2816, 3840, 4000, 4032, 4064, 2560, 3584, 3072, 0, 0, 0, 0]
def links83923 : List (Nat × Nat) := [(0, 3969), (20, 3744), (124, 2560)]

theorem reduced83923 : accepted label83923 links83923 = true := by decide +kernel
#print axioms reduced83923

end FiniteTopology.FirstLossMasks.Listed