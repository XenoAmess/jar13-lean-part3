module

public import FiniteTopologyModernSevenHeightOneProfiles
import all FiniteTopologyModernTwelveSevenSeedSources
import all FiniteTopologyModernTwelveSevenDeepRows

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenEndpoints.Target10

open Topology

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

def targetRows : Rows := [1072, 2032, 1984, 992, 0, 0, 0, 0, 0, 0, 0]

private def tips : Fin 6 → Fin 11 := ![5, 6, 7, 8, 9, 10]

private def ordinaryChart : List CategoricalPiece := [
  piece 11 [0, 1, 2, 3, 4, 6] [([0], 4), ([2], 6), ([3], 6), ([0, 4], 1), ([0, 1, 4], 6), ([0, 1, 2, 3, 4, 6], 1), ([0, 1, 2, 3, 4, 6], 4), ([0, 1, 2, 3, 4, 6], 0)],
  piece 11 [0, 1, 3, 5] [([0], 5), ([1], 5), ([3], 5), ([0, 1, 3, 5], 0)],
  piece 11 [1, 2, 3, 7] [([1], 7), ([2], 7), ([3], 7), ([1, 2, 3, 7], 1), ([1, 2, 3, 7], 4), ([1, 2, 3, 7], 0)],
  piece 11 [1, 2, 3, 8] [([1], 8), ([2], 8), ([3], 8), ([1, 2, 3, 8], 1), ([1, 2, 3, 8], 4), ([1, 2, 3, 8], 0)],
  piece 11 [1, 2, 3, 9] [([1], 9), ([2], 9), ([3], 9), ([1, 2, 3, 9], 1), ([1, 2, 3, 9], 4), ([1, 2, 3, 9], 0)],
  piece 11 [0, 1, 2, 10] [([0], 10), ([1], 10), ([2], 10), ([0, 1, 2, 10], 0)]
]

private theorem ordinary (ord : StrictOrder 11 targetRows) :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) 6 :=
  ordinary_of_height_one_clique ord tips (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkCategoricalPieces_sound ord (pieces := ordinaryChart) (by decide +kernel))

private def firstFaces : Faces := [1, 2, 4, 8, 16, 17, 18, 32, 33, 34, 40, 64, 66, 68, 72, 128, 130, 132, 136, 256, 258, 260, 264, 512, 514, 516, 520, 1024, 1025, 1026, 1028]
private def firstRows : Rows := [268435744, 554766912, 1109532672, 71582720, 96, 0, 0, 1792, 0, 0, 0, 28672, 0, 0, 0, 458752, 0, 0, 0, 7340032, 0, 0, 0, 117440512, 0, 0, 0, 1879048192, 0, 0, 0]
private def firstLeft : CategoricalPiece := piece 31 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 18, 19, 20, 23, 25, 27, 29] [([3], 18), ([4], 5), ([4, 5], 0), ([0, 4, 5], 8), ([0, 4, 5, 8], 7), ([0, 4, 5, 7, 8], 9), ([0, 4, 5, 7, 8, 9], 1), ([3, 18], 15), ([3, 15, 18], 16), ([3, 15, 16, 18], 1), ([19], 20), ([19, 20], 1), ([23], 25), ([23, 25], 2), ([2, 23, 25], 13), ([2, 13, 23, 25], 11), ([2, 11, 13, 23, 25], 12), ([2, 11, 12, 13, 23, 25], 1), ([0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 18, 19, 20, 23, 25], 29), ([27], 29), ([0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 18, 19, 20, 23, 25, 27, 29], 27), ([0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 18, 19, 20, 23, 25, 27, 29], 28), ([0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 18, 19, 20, 23, 25, 27, 29], 0)]
private def firstRight : CategoricalPiece := piece 31 [0, 1, 2, 3, 4, 6, 7, 10, 11, 14, 15, 17, 19, 21, 22, 23, 24, 26, 27, 28, 30] [([0], 28), ([4], 6), ([4, 6], 1), ([1, 4, 6], 24), ([7], 10), ([7, 10], 3), ([11], 14), ([11, 14], 3), ([15], 17), ([15, 17], 2), ([1, 4, 6, 24], 23), ([1, 4, 6, 23, 24], 26), ([1, 4, 6, 23, 24, 26], 3), ([1, 3, 4, 6, 7, 10, 11, 14, 23, 24, 26], 22), ([1, 3, 4, 6, 7, 10, 11, 14, 22, 23, 24, 26], 19), ([1, 3, 4, 6, 7, 10, 11, 14, 19, 22, 23, 24, 26], 21), ([1, 3, 4, 6, 7, 10, 11, 14, 19, 21, 22, 23, 24, 26], 2), ([1, 2, 3, 4, 6, 7, 10, 11, 14, 15, 17, 19, 21, 22, 23, 24, 26], 30), ([0, 28], 27), ([0, 27, 28], 30), ([0, 1, 2, 3, 4, 6, 7, 10, 11, 14, 15, 17, 19, 21, 22, 23, 24, 26, 27, 28, 30], 27), ([0, 1, 2, 3, 4, 6, 7, 10, 11, 14, 15, 17, 19, 21, 22, 23, 24, 26, 27, 28, 30], 28), ([0, 1, 2, 3, 4, 6, 7, 10, 11, 14, 15, 17, 19, 21, 22, 23, 24, 26, 27, 28, 30], 0)]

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
    (ofRows (TwelveDeepSevenRows.order 10) (Fin.last 11)) 7 2 6 1 := by
  let source := TwelveDeepSevenRows.order 10
  let target := orderCheck_sound (show orderCheck 11 targetRows = true by decide +kernel)
  have agrees : ∀ i j : Fin 11, strict targetRows i j =
      strict (TwelveDeepSevenRows.row 10) i.castSucc j.castSucc := by decide +kernel
  let survivorIso := TwelveDeepSevenSame.finalLabelDeleteIso source target agrees
  have initial : OrderCategoryDepthAt (CategoryOrder source) 2 2 7 2 :=
    TwelveDeepSevenRows.source_profile_of_seed_representative 9
  have connectedAndWeak := TwelveDeepSevenRows.connected_weak 10
  exact @TwelveDeepSevenSame.actual_of_ordered_endpoints (CategoryOrder source) (CategoryOrder target)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (Fin.last 11) 7 2 6 1 (by decide) connectedAndWeak.1 connectedAndWeak.2 initial
    (profile target) survivorIso

#print axioms actual

end FiniteTopology.MarkedOrder.TwelveDeepSevenEndpoints.Target10
