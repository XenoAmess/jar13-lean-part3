module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label8915 : Rows := [3584, 2560, 4032, 4032, 4032, 4032, 3072, 3072, 3072, 0, 0, 0]
def links8915 : List (Nat × Nat) := [(0, 3650), (0, 3714), (0, 3842)]

theorem reduced8915 : accepted label8915 links8915 = true := by decide +kernel
#print axioms reduced8915

end FiniteTopology.FirstLossMasks.Listed