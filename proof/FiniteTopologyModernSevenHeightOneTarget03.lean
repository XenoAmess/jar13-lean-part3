module

public import FiniteTopologyModernSevenHeightOneProfiles
import all FiniteTopologyModernTwelveSevenSeedSources
import all FiniteTopologyModernTwelveSevenDeepRows

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenEndpoints.Target03

open Topology

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

def targetRows : Rows := [1792, 2032, 1984, 1264, 0, 0, 0, 0, 0, 0, 0]

private def tips : Fin 5 → Fin 11 := ![4, 5, 6, 7, 10]

private def ordinaryChart : List CategoricalPiece := [
  piece 11 [0, 1, 2, 3, 4, 8] [([0], 8), ([2], 8), ([3], 4), ([3, 4], 1), ([1, 3, 4], 8), ([0, 1, 2, 3, 4, 8], 0)],
  piece 11 [0, 1, 2, 3, 5, 9] [([0], 9), ([2], 9), ([3], 5), ([3, 5], 1), ([1, 3, 5], 9), ([0, 1, 2, 3, 5, 9], 0)],
  piece 11 [1, 2, 3, 6] [([1], 6), ([2], 6), ([3], 6), ([1, 2, 3, 6], 1), ([1, 2, 3, 6], 8), ([1, 2, 3, 6], 0)],
  piece 11 [1, 2, 3, 7] [([1], 7), ([2], 7), ([3], 7), ([1, 2, 3, 7], 1), ([1, 2, 3, 7], 8), ([1, 2, 3, 7], 0)],
  piece 11 [0, 1, 2, 3, 10] [([0], 10), ([1], 10), ([2], 10), ([3], 10), ([0, 1, 2, 3, 10], 0)]
]

private theorem ordinary (ord : StrictOrder 11 targetRows) :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) 5 :=
  ordinary_of_height_one_clique ord tips (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkCategoricalPieces_sound ord (pieces := ordinaryChart) (by decide +kernel))

private def firstFaces : Faces := [1, 2, 4, 8, 16, 18, 24, 32, 34, 40, 64, 66, 68, 72, 128, 130, 132, 136, 256, 257, 258, 260, 512, 513, 514, 516, 1024, 1025, 1026, 1028, 1032]
private def firstRows : Rows := [143130624, 286296352, 572592128, 1073881664, 96, 0, 0, 768, 0, 0, 14336, 0, 0, 0, 229376, 0, 0, 0, 3670016, 0, 0, 0, 58720256, 0, 0, 0, 2013265920, 0, 0, 0, 0]
private def firstLeft : CategoricalPiece := piece 31 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 14, 15, 17, 18, 19, 20, 22, 23, 26, 28] [([2], 12), ([3], 17), ([4], 5), ([4, 5], 1), ([7], 8), ([7, 8], 1), ([2, 12], 10), ([2, 10, 12], 11), ([2, 10, 11, 12], 1), ([3, 17], 14), ([3, 14, 17], 15), ([3, 14, 15, 17], 1), ([22], 23), ([22, 23], 0), ([0, 22, 23], 19), ([0, 19, 22, 23], 18), ([0, 18, 19, 22, 23], 20), ([0, 18, 19, 20, 22, 23], 1), ([0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 14, 15, 17, 18, 19, 20, 22, 23], 28), ([26], 28), ([0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 14, 15, 17, 18, 19, 20, 22, 23, 26, 28], 26), ([0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 14, 15, 17, 18, 19, 20, 22, 23, 26, 28], 27), ([0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 14, 15, 17, 18, 19, 20, 22, 23, 26, 28], 0)]
private def firstRight : CategoricalPiece := piece 31 [0, 1, 2, 3, 4, 6, 7, 9, 10, 13, 14, 16, 18, 21, 22, 24, 25, 26, 27, 29, 30] [([0], 27), ([1], 24), ([4], 6), ([4, 6], 3), ([7], 9), ([7, 9], 3), ([10], 13), ([10, 13], 3), ([3, 4, 6, 7, 9, 10, 13], 30), ([14], 16), ([14, 16], 2), ([18], 21), ([18, 21], 2), ([1, 24], 22), ([1, 22, 24], 25), ([1, 22, 24, 25], 2), ([1, 2, 14, 16, 18, 21, 22, 24, 25], 29), ([0, 27], 26), ([1, 2, 14, 16, 18, 21, 22, 24, 25, 29], 26), ([0, 1, 2, 14, 16, 18, 21, 22, 24, 25, 26, 27, 29], 30), ([0, 1, 2, 3, 4, 6, 7, 9, 10, 13, 14, 16, 18, 21, 22, 24, 25, 26, 27, 29, 30], 26), ([0, 1, 2, 3, 4, 6, 7, 9, 10, 13, 14, 16, 18, 21, 22, 24, 25, 26, 27, 29, 30], 27), ([0, 1, 2, 3, 4, 6, 7, 9, 10, 13, 14, 16, 18, 21, 22, 24, 25, 26, 27, 29, 30], 0)]

private theorem positiveCover (ord : StrictOrder 11 targetRows) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 :=
  checkFirstSubdivisionCategoricalCover_sound ord (faces := firstFaces) (sd := firstRows)
    (a := firstLeft) (b := firstRight) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem denial (ord : StrictOrder 11 targetRows) :
    (1 : Nat) = 2 → ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 :=
  fun impossible => (by decide : (1 : Nat) ≠ 2) impossible |>.elim

/-- The checked row has the stated ordinary and stable depth coordinates. -/
theorem profile (ord : StrictOrder 11 targetRows) :
    OrderCategoryDepthAt (CategoryOrder ord) 2 2 5 1 :=
  profile_from_covers ord (by decide) (by decide) (by decide) (ordinary ord)
    (positiveCover ord) (denial ord) (by decide +kernel)

#print axioms profile

/-- This RC17 representative realizes its complete marked weak-deletion profile. -/
theorem actual : HasAtlasProfile
    (ofRows (TwelveDeepSevenRows.order 3) (Fin.last 11)) 7 2 5 1 := by
  let source := TwelveDeepSevenRows.order 3
  let target := orderCheck_sound (show orderCheck 11 targetRows = true by decide +kernel)
  have agrees : ∀ i j : Fin 11, strict targetRows i j =
      strict (TwelveDeepSevenRows.row 3) i.castSucc j.castSucc := by decide +kernel
  let survivorIso := TwelveDeepSevenSame.finalLabelDeleteIso source target agrees
  have initial : OrderCategoryDepthAt (CategoryOrder source) 2 2 7 2 :=
    TwelveDeepSevenRows.source_profile_of_seed_representative 3
  have connectedAndWeak := TwelveDeepSevenRows.connected_weak 3
  exact @TwelveDeepSevenSame.actual_of_ordered_endpoints (CategoryOrder source) (CategoryOrder target)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (Fin.last 11) 7 2 5 1 (by decide) connectedAndWeak.1 connectedAndWeak.2 initial
    (profile target) survivorIso

#print axioms actual

end FiniteTopology.MarkedOrder.TwelveDeepSevenEndpoints.Target03
