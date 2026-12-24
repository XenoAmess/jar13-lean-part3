module

public import FiniteTopologyTwelveDeepSixFourSeedLayout406Support

@[expose] public section
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
open WeakDeletionLevelLayouts
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)

def pairs406B10 : List (Nat × Nat) := [(9, 9), (9, 10), (9, 11), (9, 12), (9, 13), (9, 14), (9, 15), (10, 10), (10, 11), (10, 12), (10, 13), (10, 14), (10, 15), (11, 11), (11, 12), (11, 13), (11, 14), (11, 15), (12, 12), (12, 13), (12, 14), (12, 15), (13, 13), (13, 14), (13, 15), (14, 14), (14, 15), (15, 15)]
theorem checked406B10 : pairs406B10.all check406 = true := by decide +kernel
#print axioms checked406B10

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
