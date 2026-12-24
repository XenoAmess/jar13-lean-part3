module

public import FiniteTopologyTwelveDeepSixFourSeedLayout406Support

@[expose] public section
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
open WeakDeletionLevelLayouts
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)

def pairs406B08 : List (Nat × Nat) := [(6, 7), (6, 9), (6, 10), (6, 11), (6, 12), (6, 13), (6, 14), (6, 15)]
theorem checked406B08 : pairs406B08.all check406 = true := by decide +kernel
#print axioms checked406B08

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
