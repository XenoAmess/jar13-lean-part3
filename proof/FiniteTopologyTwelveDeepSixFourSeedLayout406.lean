module

public import FiniteTopologyTwelveDeepSixFourSeedLayout406B00
public import FiniteTopologyTwelveDeepSixFourSeedLayout406B01
public import FiniteTopologyTwelveDeepSixFourSeedLayout406B02
public import FiniteTopologyTwelveDeepSixFourSeedLayout406B03
public import FiniteTopologyTwelveDeepSixFourSeedLayout406B04
public import FiniteTopologyTwelveDeepSixFourSeedLayout406B05
public import FiniteTopologyTwelveDeepSixFourSeedLayout406B06
public import FiniteTopologyTwelveDeepSixFourSeedLayout406B07
public import FiniteTopologyTwelveDeepSixFourSeedLayout406B08
public import FiniteTopologyTwelveDeepSixFourSeedLayout406B09
public import FiniteTopologyTwelveDeepSixFourSeedLayout406B10

@[expose] public section
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
open WeakDeletionLevelLayouts
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)

theorem cover406 : LayoutCovered 4 0 6 := by
  apply of_pair_checks
  have split : pairs406 = pairs406B00 ++ pairs406B01 ++ pairs406B02 ++ pairs406B03 ++ pairs406B04 ++ pairs406B05 ++ pairs406B06 ++ pairs406B07 ++ pairs406B08 ++ pairs406B09 ++ pairs406B10 := by decide +kernel
  rw [split]
  simp only [List.all_append, checked406B00, checked406B01, checked406B02, checked406B03, checked406B04, checked406B05, checked406B06, checked406B07, checked406B08, checked406B09, checked406B10, Bool.and_self]

#print axioms cover406

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
