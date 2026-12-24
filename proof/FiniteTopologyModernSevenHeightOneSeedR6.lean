module

public import FiniteTopologyModernSevenHeightOneProfiles
public import FiniteTopologyModernHeightOneSecondCover
public import FiniteTopologyLSRowConnectivityCheck
import all FiniteTopologyModernTwelveSevenSeedSources
import all FiniteTopologyModernTwelveSevenDeepRows

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenEndpoints.SeedR6

open Topology

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

def targetRows : Rows := [1016, 1016, 504, 0, 0, 0, 0, 0, 0, 0]

private def tips : Fin 7 → Fin 10 := ![3, 4, 5, 6, 7, 8, 9]

private def ordinaryChart : List CategoricalPiece := [
  piece 10 [0, 1, 2, 3] [([0], 3), ([1], 3), ([2], 3), ([0, 1, 2, 3], 0)],
  piece 10 [0, 1, 2, 4] [([0], 4), ([1], 4), ([2], 4), ([0, 1, 2, 4], 0)],
  piece 10 [0, 1, 2, 5] [([0], 5), ([1], 5), ([2], 5), ([0, 1, 2, 5], 0)],
  piece 10 [0, 1, 2, 6] [([0], 6), ([1], 6), ([2], 6), ([0, 1, 2, 6], 0)],
  piece 10 [0, 1, 2, 7] [([0], 7), ([1], 7), ([2], 7), ([0, 1, 2, 7], 0)],
  piece 10 [0, 1, 2, 8] [([0], 8), ([1], 8), ([2], 8), ([0, 1, 2, 8], 0)],
  piece 10 [0, 1, 9] [([0], 9), ([1], 9), ([0, 1, 9], 0)]
]

private theorem ordinary (ord : StrictOrder 10 targetRows) :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) 7 :=
  ordinary_of_height_one_clique ord tips (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkCategoricalPieces_sound ord (pieces := ordinaryChart) (by decide +kernel))

private theorem positiveCover (ord : StrictOrder 10 targetRows) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 2)) 2 :=
  secondSubdivision_hasCategoricalOpenCover_two_of_height_le_one
    (show CategoryOrder ord from (0 : Fin 10))
    ((orderComponentCount_eq_one_iff_connected (show CategoryOrder ord from (0 : Fin 10))).mp
      (orderComponentCount_one_of_rowConnectivityCheck ord (by decide +kernel)))
    (by change ∀ a b c : Fin 10, strict targetRows a b = true →
          strict targetRows b c = true → False; decide +kernel)

private theorem denial (ord : StrictOrder 10 targetRows) :
    (2 : Nat) = 2 → ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 :=
  fun _ => DeepEightComparability.no_firstCover_of_denseHeightOneCheck ord (by decide +kernel)

/-- The checked row has the stated ordinary and stable depth coordinates. -/
theorem profile (ord : StrictOrder 10 targetRows) :
    OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  profile_from_covers ord (by decide) (by decide) (by decide) (ordinary ord)
    (positiveCover ord) (denial ord) (by decide +kernel)

#print axioms profile

end FiniteTopology.MarkedOrder.TwelveDeepSevenEndpoints.SeedR6
