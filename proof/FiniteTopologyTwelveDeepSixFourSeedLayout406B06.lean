module

public import FiniteTopologyTwelveDeepSixFourSeedLayout406Support

@[expose] public section
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
open WeakDeletionLevelLayouts
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)

def pairs406B06 : List (Nat × Nat) := [(5, 7), (5, 9), (5, 10), (5, 11), (5, 12), (5, 13), (5, 14), (5, 15)]
theorem checked406B06 : pairs406B06.all check406 = true := by decide +kernel
#print axioms checked406B06

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
