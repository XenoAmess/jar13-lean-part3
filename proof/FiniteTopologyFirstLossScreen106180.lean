module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label106180 : Rows := [3840, 2816, 4080, 4080, 3264, 3264, 3072, 3072, 0, 0, 0, 0]
def links106180 : List (Nat × Nat) := [(0, 3906), (0, 3970), (0, 4050), (0, 4066)]

theorem reduced106180 : accepted label106180 links106180 = true := by decide +kernel
#print axioms reduced106180

end FiniteTopology.FirstLossMasks.Listed