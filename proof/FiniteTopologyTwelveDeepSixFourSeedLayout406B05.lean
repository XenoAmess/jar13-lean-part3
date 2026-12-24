module

public import FiniteTopologyTwelveDeepSixFourSeedLayout406Support

@[expose] public section
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
open WeakDeletionLevelLayouts
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)

def pairs406B05 : List (Nat × Nat) := [(5, 6)]
theorem checked406B05 : pairs406B05.all check406 = true := by decide +kernel
#print axioms checked406B05

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
