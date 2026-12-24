module

public import FiniteTopologyTwelveDeepSixFourSeedLayout406Support

@[expose] public section
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
open WeakDeletionLevelLayouts
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)

def pairs406B00 : List (Nat × Nat) := [(3, 3)]
theorem checked406B00 : pairs406B00.all check406 = true := by decide +kernel
#print axioms checked406B00

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
