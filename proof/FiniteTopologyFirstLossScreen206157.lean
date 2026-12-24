module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label206157 : Rows := [3840, 4000, 4032, 4032, 3808, 3584, 3584, 3584, 0, 0, 0, 0]
def links206157 : List (Nat × Nat) := [(126, 1536), (126, 2560), (126, 3072), (126, 3584), (319, 0)]

theorem reduced206157 : accepted label206157 links206157 = true := by decide +kernel
#print axioms reduced206157

end FiniteTopology.FirstLossMasks.Listed