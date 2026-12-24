module

public import FiniteTopologyModernSevenHigherProfiles
import all FiniteTopologyModernTwelveSevenDeepRows

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenEndpoints.Higher24

open Topology

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

namespace After

def coreRows : Rows := [504, 504, 504, 0, 0, 0, 0, 0, 0]

private def tips : Fin 6 → Fin 9 := ![3, 4, 5, 6, 7, 8]

private def cycles : Fin 6 → Fin 6 → PairCycle 9 := ![
  ![⟨0,0,[]⟩, ⟨0,1,[0, 16, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 32, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[0, 16, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[0, 32, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[0, 32, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 32, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

private def ordinaryChart : List CategoricalPiece := [
  piece 9 [0, 1, 2, 3] [([0], 3), ([1], 3), ([2], 3), ([0, 1, 2, 3], 0)],
  piece 9 [0, 1, 2, 4] [([0], 4), ([1], 4), ([2], 4), ([0, 1, 2, 4], 0)],
  piece 9 [0, 1, 2, 5] [([0], 5), ([1], 5), ([2], 5), ([0, 1, 2, 5], 0)],
  piece 9 [0, 1, 2, 6] [([0], 6), ([1], 6), ([2], 6), ([0, 1, 2, 6], 0)],
  piece 9 [0, 1, 2, 7] [([0], 7), ([1], 7), ([2], 7), ([0, 1, 2, 7], 0)],
  piece 9 [0, 1, 2, 8] [([0], 8), ([1], 8), ([2], 8), ([0, 1, 2, 8], 0)]
]

private def left : CategoricalPiece := piece 9 [0, 1] [([1], 3), ([1], 0)]

private def right : CategoricalPiece := piece 9 [2, 3, 4, 5, 6, 7, 8] [([3], 2), ([4], 2), ([5], 2), ([6], 2), ([7], 2), ([2, 3, 4, 5, 6, 7], 8), ([2, 3, 4, 5, 6, 7, 8], 0)]

private theorem coreProfile (ord : StrictOrder 9 coreRows) :
    OrderCategoryDepthAt (CategoryOrder ord) 2 2 6 2 :=
  profile_from_covers ord (by decide) (by decide) (by decide)
    (ordinary_of_pairCycles ord tips cycles (by decide +kernel)
      (checkCategoricalPieces_sound ord (pieces := ordinaryChart) (by decide +kernel)))
    (secondCover_of_checked_suborders ord 0 left right (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
    (fun _ => DeepEightComparability.no_firstCover_of_encodedDenseRetract ord
      (orderCheck_sound (show orderCheck 8 [248,248,248,0,0,0,0,0] = true by decide +kernel))
      ![0, 1, 2, 3, 4, 5, 6, 7] ![0, 1, 2, 3, 4, 5, 6, 7, 3] (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

private def keptRows0 : Rows := [1016, 1008, 1016, 512, 0, 0, 0, 0, 0, 0]
private def keptRows1 : Rows := [504, 504, 504, 0, 0, 0, 0, 0, 0]

def endpointRows : Rows := [2040, 2024, 2032, 512, 1024, 0, 0, 0, 0, 0, 0]

theorem profile (ord0 : StrictOrder 11 endpointRows) :
    OrderCategoryDepthAt (CategoryOrder ord0) 2 2 6 2 := by
  let ord1 : StrictOrder 10 keptRows0 := orderCheck_sound (by decide +kernel)
  let ord2 : StrictOrder 9 keptRows1 := orderCheck_sound (by decide +kernel)
  have initial := coreProfile ord2
  have fold1 := profile_lift_checked_beat ord1 ord2 3 9
    (by decide +kernel) (by decide +kernel) initial
  have fold0 := profile_lift_checked_beat ord0 ord1 3 9
    (by decide +kernel) (by decide +kernel) fold1
  exact fold0

#print axioms profile

end After

namespace Before

def coreRows : Rows := [4088, 4072, 4080, 2560, 3072, 0, 0, 0, 0, 0, 0, 0]

private def tips : Fin 7 → Fin 12 := ![5, 6, 7, 8, 9, 10, 11]

private def cycles : Fin 7 → Fin 7 → PairCycle 12 := ![
  ![⟨0,0,[]⟩, ⟨0,1,[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

private def ordinaryChart : List CategoricalPiece := [
  piece 12 [0, 1, 2, 5] [([0], 5), ([1], 5), ([2], 5), ([0, 1, 2, 5], 0)],
  piece 12 [0, 1, 2, 6] [([0], 6), ([1], 6), ([2], 6), ([0, 1, 2, 6], 0)],
  piece 12 [0, 1, 2, 7] [([0], 7), ([1], 7), ([2], 7), ([0, 1, 2, 7], 0)],
  piece 12 [0, 1, 2, 8] [([0], 8), ([1], 8), ([2], 8), ([0, 1, 2, 8], 0)],
  piece 12 [0, 1, 2, 3, 9] [([0], 3), ([1], 3), ([2], 9), ([0, 1, 3], 9), ([0, 1, 2, 3, 9], 0)],
  piece 12 [0, 1, 2, 4, 10] [([0], 4), ([1], 10), ([2], 4), ([0, 2, 4], 10), ([0, 1, 2, 4, 10], 0)],
  piece 12 [0, 1, 2, 3, 4, 11] [([1], 3), ([2], 4), ([1, 3], 0), ([0, 1, 3], 4), ([0, 1, 2, 3, 4], 11), ([0, 1, 2, 3, 4, 11], 0)]
]

private def left : CategoricalPiece := piece 12 [1, 2] [([1], 3), ([1], 0), ([2], 4), ([2], 0)]

private def right : CategoricalPiece := piece 12 [0, 3, 4, 5, 6, 7, 8, 9, 10, 11] [([3], 0), ([4], 0), ([5], 0), ([6], 0), ([7], 0), ([8], 0), ([9], 0), ([10], 0), ([0, 3, 4, 5, 6, 7, 8, 9, 10], 11), ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11], 0)]

private theorem coreProfile (ord : StrictOrder 12 coreRows) :
    OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  profile_from_covers ord (by decide) (by decide) (by decide)
    (ordinary_of_pairCycles ord tips cycles (by decide +kernel)
      (checkCategoricalPieces_sound ord (pieces := ordinaryChart) (by decide +kernel)))
    (secondCover_of_checked_suborders ord 0 left right (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
    (fun _ => DeepEightComparability.no_firstCover_of_encodedDenseRetract ord
      (orderCheck_sound (show orderCheck 8 [248,248,248,0,0,0,0,0] = true by decide +kernel))
      ![0, 1, 2, 5, 6, 7, 8, 9] ![0, 1, 2, 7, 7, 3, 4, 5, 6, 7, 7, 7] (by decide +kernel) (by decide +kernel))
    (by decide +kernel)


def endpointRows : Rows := [4088, 4072, 4080, 2560, 3072, 0, 0, 0, 0, 0, 0, 0]

theorem profile (ord0 : StrictOrder 12 endpointRows) :
    OrderCategoryDepthAt (CategoryOrder ord0) 2 2 7 2 := by
  exact coreProfile ord0

#print axioms profile

end Before

theorem actual : HasAtlasProfile
    (ofRows (TwelveDeepSevenRows.order 24) (Fin.last 11)) 7 2 6 2 := by
  let source := TwelveDeepSevenRows.order 24
  have before : OrderCategoryDepthAt (CategoryOrder source) 2 2 7 2 :=
    Before.profile source
  let target := orderCheck_sound (show orderCheck 11 After.endpointRows = true by decide +kernel)
  have agrees : ∀ a b : Fin 11, strict After.endpointRows a b =
      strict (TwelveDeepSevenRows.row 24) a.castSucc b.castSucc := by decide +kernel
  let survivorIso := TwelveDeepSevenSame.finalLabelDeleteIso source target agrees
  have connectedAndWeak := TwelveDeepSevenRows.connected_weak 24
  exact @TwelveDeepSevenSame.actual_of_ordered_endpoints (CategoryOrder source) (CategoryOrder target)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (Fin.last 11) 7 2 6 2 (by decide) connectedAndWeak.1 connectedAndWeak.2 before
    (After.profile target) survivorIso

#print axioms actual

end FiniteTopology.MarkedOrder.TwelveDeepSevenEndpoints.Higher24
