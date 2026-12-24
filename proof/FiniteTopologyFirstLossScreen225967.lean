module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label225967 : Rows := [3840, 4048, 4064, 4080, 3840, 3840, 3840, 3840, 0, 0, 0, 0]
def links225967 : List (Nat × Nat) := [(62, 768), (62, 1280), (62, 1536), (62, 1792), (62, 2304), (62, 2560), (62, 2816), (62, 3072), (62, 3328), (62, 3584), (62, 3840)]

theorem reduced225967 : accepted label225967 links225967 = true := by decide +kernel
#print axioms reduced225967

end FiniteTopology.FirstLossMasks.Listed