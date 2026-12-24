module

public import FiniteTopologyTwelveDeepSixFourSeedSift

@[expose] public section
set_option maxRecDepth 50000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
open Topology WeakDeletionLevelLayouts R490FloorChecks WeakDeletionMaskedBeat
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)


theorem cover307 : LayoutCovered 3 0 7 := by
  apply of_base_tests rfl
  apply List.all_eq_true.mp
  decide +kernel

#print axioms cover307
end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
