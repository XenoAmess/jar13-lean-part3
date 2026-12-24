module

public import FiniteTopologyTwelveDeepSixFourSeedLayout406Support

@[expose] public section
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
open WeakDeletionLevelLayouts
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)

def pairs406B04 : List (Nat × Nat) := [(5, 5)]
theorem checked406B04 : pairs406B04.all check406 = true := by decide +kernel
#print axioms checked406B04

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
