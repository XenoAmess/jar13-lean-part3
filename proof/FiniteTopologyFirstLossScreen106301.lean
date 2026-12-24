module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label106301 : Rows := [3840, 3840, 3824, 4080, 3776, 3776, 3584, 3584, 0, 0, 0, 0]
def links106301 : List (Nat × Nat) := [(287, 0), (303, 0), (383, 0), (447, 0)]

theorem reduced106301 : accepted label106301 links106301 = true := by decide +kernel
#print axioms reduced106301

end FiniteTopology.FirstLossMasks.Listed