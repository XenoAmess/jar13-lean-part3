module

public import FiniteTopologyTwelveDeepSixFourSeedLayout406Support

@[expose] public section
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
open WeakDeletionLevelLayouts
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)

def pairs406B09 : List (Nat × Nat) := [(7, 7), (7, 9), (7, 10), (7, 11), (7, 12), (7, 13), (7, 14), (7, 15)]
theorem checked406B09 : pairs406B09.all check406 = true := by decide +kernel
#print axioms checked406B09

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
