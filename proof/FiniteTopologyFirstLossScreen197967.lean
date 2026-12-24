module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label197967 : Rows := [3840, 3984, 4064, 4080, 3072, 2560, 3584, 3072, 0, 0, 0, 0]
def links197967 : List (Nat × Nat) := [(12, 3744), (94, 3072)]

theorem reduced197967 : accepted label197967 links197967 = true := by decide +kernel
#print axioms reduced197967

end FiniteTopology.FirstLossMasks.Listed