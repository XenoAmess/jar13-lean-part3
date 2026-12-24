module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label219397 : Rows := [3840, 4032, 4080, 4080, 2816, 2816, 3072, 3072, 0, 0, 0, 0]
def links219397 : List (Nat × Nat) := [(12, 3920), (12, 3936), (12, 3984), (12, 4000)]

theorem reduced219397 : accepted label219397 links219397 = true := by decide +kernel
#print axioms reduced219397

end FiniteTopology.FirstLossMasks.Listed