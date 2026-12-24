module

public import FiniteTopologyModernSevenHeightOneProfiles
public import FiniteTopologyModernHeightOneSecondCover
public import FiniteTopologyLSRowConnectivityCheck
import all FiniteTopologyModernTwelveSevenSeedSources
import all FiniteTopologyModernTwelveSevenDeepRows

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenEndpoints.Target05

open Topology

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

def targetRows : Rows := [48, 2032, 1984, 2016, 0, 0, 0, 0, 0, 0, 0]

private def tips : Fin 6 → Fin 11 := ![5, 6, 7, 8, 9, 10]

private def ordinaryChart : List CategoricalPiece := [
  piece 11 [0, 1, 2, 3, 4, 6] [([0], 4), ([2], 6), ([3], 6), ([0, 4], 1), ([0, 1, 4], 6), ([0, 1, 2, 3, 4, 6], 1), ([0, 1, 2, 3, 4, 6], 4), ([0, 1, 2, 3, 4, 6], 0)],
  piece 11 [0, 1, 3, 5] [([0], 5), ([1], 5), ([3], 5), ([0, 1, 3, 5], 0)],
  piece 11 [1, 2, 3, 7] [([1], 7), ([2], 7), ([3], 7), ([1, 2, 3, 7], 1), ([1, 2, 3, 7], 4), ([1, 2, 3, 7], 0)],
  piece 11 [1, 2, 3, 8] [([1], 8), ([2], 8), ([3], 8), ([1, 2, 3, 8], 1), ([1, 2, 3, 8], 4), ([1, 2, 3, 8], 0)],
  piece 11 [1, 2, 3, 9] [([1], 9), ([2], 9), ([3], 9), ([1, 2, 3, 9], 1), ([1, 2, 3, 9], 4), ([1, 2, 3, 9], 0)],
  piece 11 [1, 2, 3, 10] [([1], 10), ([2], 10), ([3], 10), ([1, 2, 3, 10], 1), ([1, 2, 3, 10], 4), ([1, 2, 3, 10], 0)]
]

private theorem ordinary (ord : StrictOrder 11 targetRows) :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) 6 :=
  ordinary_of_height_one_clique ord tips (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkCategoricalPieces_sound ord (pieces := ordinaryChart) (by decide +kernel))

private theorem positiveCover (ord : StrictOrder 11 targetRows) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 2)) 2 :=
  secondSubdivision_hasCategoricalOpenCover_two_of_height_le_one
    (show CategoryOrder ord from (0 : Fin 11))
    ((orderComponentCount_eq_one_iff_connected (show CategoryOrder ord from (0 : Fin 11))).mp
      (orderComponentCount_one_of_rowConnectivityCheck ord (by decide +kernel)))
    (by change ∀ a b c : Fin 11, strict targetRows a b = true →
          strict targetRows b c = true → False; decide +kernel)

private theorem denial (ord : StrictOrder 11 targetRows) :
    (2 : Nat) = 2 → ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 :=
  fun _ => DeepEightComparability.no_firstCover_of_encodedDenseRetract ord
    (orderCheck_sound (show orderCheck 8 [248, 248, 248, 0, 0, 0, 0, 0] = true by decide +kernel))
    (![1, 2, 3, 6, 7, 8, 9, 10]) (![0, 0, 1, 2, 3, 3, 3, 4, 5, 6, 7]) (by decide +kernel) (by decide +kernel)

/-- The checked row has the stated ordinary and stable depth coordinates. -/
theorem profile (ord : StrictOrder 11 targetRows) :
    OrderCategoryDepthAt (CategoryOrder ord) 2 2 6 2 :=
  profile_from_covers ord (by decide) (by decide) (by decide) (ordinary ord)
    (positiveCover ord) (denial ord) (by decide +kernel)

#print axioms profile

/-- This RC17 representative realizes its complete marked weak-deletion profile. -/
theorem actual : HasAtlasProfile
    (ofRows (TwelveDeepSevenRows.order 5) (Fin.last 11)) 7 2 6 2 := by
  let source := TwelveDeepSevenRows.order 5
  let target := orderCheck_sound (show orderCheck 11 targetRows = true by decide +kernel)
  have agrees : ∀ i j : Fin 11, strict targetRows i j =
      strict (TwelveDeepSevenRows.row 5) i.castSucc j.castSucc := by decide +kernel
  let survivorIso := TwelveDeepSevenSame.finalLabelDeleteIso source target agrees
  have initial : OrderCategoryDepthAt (CategoryOrder source) 2 2 7 2 :=
    TwelveDeepSevenRows.source_profile_of_seed_representative 5
  have connectedAndWeak := TwelveDeepSevenRows.connected_weak 5
  exact @TwelveDeepSevenSame.actual_of_ordered_endpoints (CategoryOrder source) (CategoryOrder target)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (Fin.last 11) 7 2 6 2 (by decide) connectedAndWeak.1 connectedAndWeak.2 initial
    (profile target) survivorIso

#print axioms actual

end FiniteTopology.MarkedOrder.TwelveDeepSevenEndpoints.Target05
