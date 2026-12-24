module

public import FiniteTopologyTwelveDeepSixFourSeedLayout406Support

@[expose] public section
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
open WeakDeletionLevelLayouts
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)

def pairs406B03 : List (Nat × Nat) := [(3, 7), (3, 9), (3, 10), (3, 11), (3, 12), (3, 13), (3, 14), (3, 15)]
theorem checked406B03 : pairs406B03.all check406 = true := by decide +kernel
#print axioms checked406B03

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
