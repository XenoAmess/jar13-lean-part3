module

public import FiniteTopologyFirstLossListedScreen

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def label61291 : Rows := [3584, 3840, 3936, 4000, 4032, 3840, 3840, 3840, 0, 0, 0, 0]
def links61291 : List (Nat × Nat) := [(0, 4076), (0, 4084), (0, 4088), (124, 768), (124, 1280), (124, 1536), (124, 1792), (124, 2304), (124, 2560), (124, 2816), (124, 3072), (124, 3328), (124, 3584), (124, 3840), (188, 768), (188, 1280), (188, 1536), (188, 1792), (188, 2304), (188, 2560), (188, 2816), (188, 3072), (188, 3328), (188, 3584), (188, 3840), (220, 768), (220, 1280), (220, 1536), (220, 1792), (220, 2304), (220, 2560), (220, 2816), (220, 3072), (220, 3328), (220, 3584), (220, 3840)]

theorem reduced61291 : accepted label61291 links61291 = true := by decide +kernel
#print axioms reduced61291

end FiniteTopology.FirstLossMasks.Listed