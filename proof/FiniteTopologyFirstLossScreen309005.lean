module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label309005 : Rows := [3968, 4064, 4064, 4064, 4064, 3072, 2560, 3072, 0, 0, 0, 0]
def links309005 : List (Nat × Nat) := [(6, 3680), (6, 3776), (10, 3680), (10, 3776), (12, 3680), (12, 3776), (14, 3680), (14, 3776), (18, 3680), (18, 3776), (20, 3680), (20, 3776), (22, 3680), (22, 3776), (24, 3680), (24, 3776), (26, 3680), (26, 3776), (28, 3680), (28, 3776), (30, 3680), (30, 3776)]

theorem reduced309005 : accepted label309005 links309005 = true := by decide +kernel
#print axioms reduced309005

end FiniteTopology.FirstLossMasks.Listed