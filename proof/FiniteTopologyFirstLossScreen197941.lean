module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label197941 : Rows := [3840, 3984, 4064, 4080, 3584, 2560, 2560, 3072, 0, 0, 0, 0]
def links197941 : List (Nat × Nat) := [(12, 3744), (12, 3776), (62, 2560), (94, 2560)]

theorem reduced197941 : accepted label197941 links197941 = true := by decide +kernel
#print axioms reduced197941

end FiniteTopology.FirstLossMasks.Listed