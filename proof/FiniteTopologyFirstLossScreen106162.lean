module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label106162 : Rows := [3840, 3840, 4080, 4080, 3264, 3776, 3072, 3072, 0, 0, 0, 0]
def links106162 : List (Nat × Nat) := [(639, 0), (703, 0)]

theorem reduced106162 : accepted label106162 links106162 = true := by decide +kernel
#print axioms reduced106162

end FiniteTopology.FirstLossMasks.Listed