module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label163326 : Rows := [3840, 3936, 4000, 4032, 4064, 1536, 2560, 3072, 0, 0, 0, 0]
def links163326 : List (Nat × Nat) := [(18, 3680), (20, 3744), (24, 3776)]

theorem reduced163326 : accepted label163326 links163326 = true := by decide +kernel
#print axioms reduced163326

end FiniteTopology.FirstLossMasks.Listed