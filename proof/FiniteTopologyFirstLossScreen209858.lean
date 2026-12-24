module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label209858 : Rows := [3840, 4016, 4048, 4064, 3840, 3840, 3840, 3584, 0, 0, 0, 0]
def links209858 : List (Nat × Nat) := [(62, 768), (62, 1280), (62, 1536), (62, 1792), (62, 2304), (62, 2560), (62, 2816), (62, 3072), (62, 3328), (62, 3584), (62, 3840), (94, 768), (94, 1280), (94, 1536), (94, 1792), (94, 2304), (94, 2560), (94, 2816), (94, 3072), (94, 3328), (94, 3584), (94, 3840), (110, 768), (110, 1280), (110, 1536), (110, 1792), (110, 2304), (110, 2560), (110, 2816), (110, 3072), (110, 3328), (110, 3584), (110, 3840)]

theorem reduced209858 : accepted label209858 links209858 = true := by decide +kernel
#print axioms reduced209858

end FiniteTopology.FirstLossMasks.Listed