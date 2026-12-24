module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label106336 : Rows := [3840, 3840, 3824, 4080, 3776, 3776, 3072, 3072, 0, 0, 0, 0]
def links106336 : List (Nat × Nat) := [(287, 0), (303, 0), (383, 0), (447, 0)]

theorem reduced106336 : accepted label106336 links106336 = true := by decide +kernel
#print axioms reduced106336

end FiniteTopology.FirstLossMasks.Listed