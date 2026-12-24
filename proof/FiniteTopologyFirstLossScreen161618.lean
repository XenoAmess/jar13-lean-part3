module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label161618 : Rows := [3840, 3936, 4000, 4032, 4032, 2560, 3072, 3584, 0, 0, 0, 0]
def links161618 : List (Nat × Nat) := [(190, 2560)]

theorem reduced161618 : accepted label161618 links161618 = true := by decide +kernel
#print axioms reduced161618

end FiniteTopology.FirstLossMasks.Listed