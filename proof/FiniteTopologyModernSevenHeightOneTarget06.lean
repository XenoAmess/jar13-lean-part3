module

public import FiniteTopologyModernSevenHeightOneProfiles
import all FiniteTopologyModernTwelveSevenSeedSources
import all FiniteTopologyModernTwelveSevenDeepRows

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenEndpoints.Target06

open Topology

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

def targetRows : Rows := [0, 2032, 1009, 1985, 0, 0, 0, 0, 0, 0, 0]

private def tips : Fin 6 → Fin 11 := ![4, 5, 6, 7, 8, 9]

private def ordinaryChart : List CategoricalPiece := [
  piece 11 [0, 1, 2, 3, 4] [([1], 4), ([3], 0), ([0, 3], 2), ([0, 2, 3], 4), ([0, 1, 2, 3, 4], 2), ([0, 1, 2, 3, 4], 0)],
  piece 11 [1, 2, 3, 5, 10] [([2], 5), ([3], 10), ([2, 5], 1), ([1, 2, 5], 10), ([1, 2, 3, 5, 10], 3), ([1, 2, 3, 5, 10], 0)],
  piece 11 [1, 2, 3, 6] [([1], 6), ([2], 6), ([3], 6), ([1, 2, 3, 6], 2), ([1, 2, 3, 6], 0)],
  piece 11 [1, 2, 3, 7] [([1], 7), ([2], 7), ([3], 7), ([1, 2, 3, 7], 2), ([1, 2, 3, 7], 0)],
  piece 11 [1, 2, 3, 8] [([1], 8), ([2], 8), ([3], 8), ([1, 2, 3, 8], 2), ([1, 2, 3, 8], 0)],
  piece 11 [1, 2, 3, 9] [([1], 9), ([2], 9), ([3], 9), ([1, 2, 3, 9], 2), ([1, 2, 3, 9], 0)]
]

private theorem ordinary (ord : StrictOrder 11 targetRows) :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) 6 :=
  ordinary_of_height_one_clique ord tips (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkCategoricalPieces_sound ord (pieces := ordinaryChart) (by decide +kernel))

private def firstFaces : Faces := [1, 2, 4, 5, 8, 9, 16, 18, 20, 32, 34, 36, 64, 66, 68, 72, 128, 130, 132, 136, 256, 258, 260, 264, 512, 514, 516, 520, 1024, 1026, 1032]
private def firstRows : Rows := [40, 572662912, 71584008, 0, 1216905248, 0, 384, 0, 0, 3072, 0, 0, 57344, 0, 0, 0, 917504, 0, 0, 0, 14680064, 0, 0, 0, 234881024, 0, 0, 0, 1610612736, 0, 0]
private def firstLeft : CategoricalPiece := piece 31 [0, 1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 14, 16, 17, 19, 20, 21, 24, 26, 28, 29] [([0], 3), ([0, 3], 2), ([4], 19), ([6], 7), ([6, 7], 1), ([9], 10), ([9, 10], 1), ([4, 19], 16), ([4, 16, 19], 17), ([4, 16, 17, 19], 1), ([20], 21), ([20, 21], 1), ([24], 26), ([24, 26], 2), ([0, 2, 3, 24, 26], 14), ([0, 2, 3, 14, 24, 26], 12), ([0, 2, 3, 12, 14, 24, 26], 13), ([0, 2, 3, 12, 13, 14, 24, 26], 1), ([0, 1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 14, 16, 17, 19, 20, 21, 24, 26], 29), ([28], 29), ([0, 1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 14, 16, 17, 19, 20, 21, 24, 26, 28, 29], 28), ([0, 1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 14, 16, 17, 19, 20, 21, 24, 26, 28, 29], 30), ([0, 1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 14, 16, 17, 19, 20, 21, 24, 26, 28, 29], 4), ([0, 1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 14, 16, 17, 19, 20, 21, 24, 26, 28, 29], 5), ([0, 1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 14, 16, 17, 19, 20, 21, 24, 26, 28, 29], 0)]
private def firstRight : CategoricalPiece := piece 31 [0, 1, 2, 4, 5, 6, 8, 9, 11, 12, 15, 16, 18, 20, 22, 23, 24, 25, 27, 28, 30] [([0], 5), ([1], 25), ([0, 5], 4), ([6], 8), ([6, 8], 2), ([9], 11), ([9, 11], 2), ([12], 15), ([12, 15], 4), ([16], 18), ([16, 18], 2), ([2, 6, 8, 9, 11, 16, 18], 22), ([2, 6, 8, 9, 11, 16, 18, 22], 20), ([2, 6, 8, 9, 11, 16, 18, 20, 22], 23), ([2, 6, 8, 9, 11, 16, 18, 20, 22, 23], 4), ([1, 25], 24), ([1, 24, 25], 27), ([1, 24, 25, 27], 4), ([0, 1, 2, 4, 5, 6, 8, 9, 11, 12, 15, 16, 18, 20, 22, 23, 24, 25, 27], 30), ([28], 30), ([0, 1, 2, 4, 5, 6, 8, 9, 11, 12, 15, 16, 18, 20, 22, 23, 24, 25, 27, 28, 30], 4), ([0, 1, 2, 4, 5, 6, 8, 9, 11, 12, 15, 16, 18, 20, 22, 23, 24, 25, 27, 28, 30], 5), ([0, 1, 2, 4, 5, 6, 8, 9, 11, 12, 15, 16, 18, 20, 22, 23, 24, 25, 27, 28, 30], 0)]

private theorem positiveCover (ord : StrictOrder 11 targetRows) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 :=
  checkFirstSubdivisionCategoricalCover_sound ord (faces := firstFaces) (sd := firstRows)
    (a := firstLeft) (b := firstRight) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem denial (ord : StrictOrder 11 targetRows) :
    (1 : Nat) = 2 → ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 :=
  fun impossible => (by decide : (1 : Nat) ≠ 2) impossible |>.elim

/-- The checked row has the stated ordinary and stable depth coordinates. -/
theorem profile (ord : StrictOrder 11 targetRows) :
    OrderCategoryDepthAt (CategoryOrder ord) 2 2 6 1 :=
  profile_from_covers ord (by decide) (by decide) (by decide) (ordinary ord)
    (positiveCover ord) (denial ord) (by decide +kernel)

#print axioms profile

/-- This RC17 representative realizes its complete marked weak-deletion profile. -/
theorem actual : HasAtlasProfile
    (ofRows (TwelveDeepSevenRows.order 6) (Fin.last 11)) 7 2 6 1 := by
  let source := TwelveDeepSevenRows.order 6
  let target := orderCheck_sound (show orderCheck 11 targetRows = true by decide +kernel)
  have agrees : ∀ i j : Fin 11, strict targetRows i j =
      strict (TwelveDeepSevenRows.row 6) i.castSucc j.castSucc := by decide +kernel
  let survivorIso := TwelveDeepSevenSame.finalLabelDeleteIso source target agrees
  have initial : OrderCategoryDepthAt (CategoryOrder source) 2 2 7 2 :=
    TwelveDeepSevenRows.source_profile_of_seed_representative 6
  have connectedAndWeak := TwelveDeepSevenRows.connected_weak 6
  exact @TwelveDeepSevenSame.actual_of_ordered_endpoints (CategoryOrder source) (CategoryOrder target)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (Fin.last 11) 7 2 6 1 (by decide) connectedAndWeak.1 connectedAndWeak.2 initial
    (profile target) survivorIso

#print axioms actual

end FiniteTopology.MarkedOrder.TwelveDeepSevenEndpoints.Target06
