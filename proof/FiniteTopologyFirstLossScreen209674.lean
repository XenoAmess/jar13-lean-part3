module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label209674 : Rows := [3840, 4016, 4048, 4064, 3584, 3840, 3840, 3840, 0, 0, 0, 0]
def links209674 : List (Nat × Nat) := [(62, 1536), (62, 2560), (62, 3072), (62, 3584), (94, 1536), (94, 2560), (94, 3072), (94, 3584), (110, 768), (110, 1280), (110, 1536), (110, 1792), (110, 2304), (110, 2560), (110, 2816), (110, 3072), (110, 3328), (110, 3584), (110, 3840)]

theorem reduced209674 : accepted label209674 links209674 = true := by decide +kernel
#print axioms reduced209674

end FiniteTopology.FirstLossMasks.Listed