module

public import FiniteTopologyR865OriginalLowTargetPadding

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.LegacyLowTargets

open Topology ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 95000

local instance {n : Nat} {r : Rows} (h : StrictOrder n r) : Fintype (CategoryOrder h) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (h : StrictOrder n r) : DecidableEq (CategoryOrder h) :=
  inferInstanceAs (DecidableEq (Fin n))

namespace Model4

def sourceRows : Rows := [1008, 752, 496, 112, 0, 0, 0, 0, 128, 128]
def intermediateRows : Rows := [496, 240, 496, 112, 0, 0, 0, 0, 128]
def targetRows : Rows := [496, 368, 240, 112, 0, 0, 0, 0, 0]
def sourceOrder : StrictOrder 10 sourceRows := orderCheck_sound (by decide +kernel)
def intermediateOrder : StrictOrder 9 intermediateRows := orderCheck_sound (by decide +kernel)
def targetOrder : StrictOrder 9 targetRows := orderCheck_sound (by decide +kernel)
def mark : Fin 10 := 7
def tips : Fin 4 → Fin 9 := ![4, 5, 6, 8]


def seedRows : Rows := [240, 240, 240, 112, 0, 0, 0, 0]
theorem seedOrder : StrictOrder 8 seedRows := orderCheck_sound (by decide +kernel)

private def seedTips : Fin 4 → Fin 8 := ![4, 5, 6, 7]
private def seedPieces : List CategoricalPiece := [⟨[0, 1, 2, 3, 4], [[0, 1, 2, 3, 4, 5, 6, 7], [4, 4, 4, 4, 4, 4, 4, 4]]⟩, ⟨[0, 1, 2, 3, 5], [[0, 1, 2, 3, 4, 5, 6, 7], [5, 5, 5, 5, 5, 5, 5, 5]]⟩, ⟨[0, 1, 2, 3, 6], [[0, 1, 2, 3, 4, 5, 6, 7], [6, 6, 6, 6, 6, 6, 6, 6]]⟩, ⟨[0, 1, 2, 7], [[0, 1, 2, 3, 4, 5, 6, 7], [7, 7, 7, 7, 7, 7, 7, 7]]⟩]

private theorem seedOrdinary :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder seedOrder)) 4 :=
  TwelveDeepSevenEndpoints.ordinary_of_height_one_clique seedOrder seedTips
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkCategoricalPieces_sound seedOrder (pieces := seedPieces) (by decide +kernel))

private theorem seedProfile : OrderCategoryDepthAt (CategoryOrder seedOrder) 2 2 4 2 :=
  graphDepthTwoWhole seedOrder (by decide) (by decide +kernel) seedOrdinary 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder sourceOrder) 2 2 4 2 := by
  have ninth := addBeatProfile intermediateOrder seedOrder 8
    (by decide +kernel) (by decide +kernel) seedProfile
  exact addBeatProfile sourceOrder intermediateOrder 9
    (by decide +kernel) (by decide +kernel) ninth

theorem targetCover :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder targetOrder) 1)) 2 := by
  exact checkFirstSubdivisionBeatCover_sound targetOrder
    (faces := [1, 2, 4, 8, 16, 17, 18, 20, 24, 32, 33, 34, 36, 40, 64, 65, 66, 68, 72, 128, 129, 132, 256, 257, 258]) (sd := [9471008, 16844864, 2232448, 270592, 480, 0, 0, 0, 0, 15360, 0, 0, 0, 0, 491520, 0, 0, 0, 0, 3145728, 0, 0, 25165824, 0, 0]) (a := ⟨[17, 20, 40, 66, 68, 72, 129, 258], [⟨9, 13, true⟩, ⟨13, 3, false⟩, ⟨3, 18, true⟩, ⟨18, 14, false⟩, ⟨19, 20, true⟩, ⟨20, 0, false⟩, ⟨0, 5, true⟩, ⟨5, 4, false⟩, ⟨4, 7, true⟩, ⟨7, 2, false⟩, ⟨2, 17, true⟩, ⟨17, 14, false⟩, ⟨14, 16, true⟩, ⟨16, 1, false⟩, ⟨1, 24, true⟩, ⟨22, 24, true⟩]⟩) (b := ⟨[18, 24, 33, 34, 36, 65, 132, 257], [⟨3, 8, true⟩, ⟨8, 4, false⟩, ⟨4, 6, true⟩, ⟨6, 1, false⟩, ⟨1, 11, true⟩, ⟨11, 9, false⟩, ⟨14, 15, true⟩, ⟨15, 0, false⟩, ⟨19, 21, true⟩, ⟨21, 2, false⟩, ⟨2, 12, true⟩, ⟨12, 9, false⟩, ⟨9, 10, true⟩, ⟨10, 0, false⟩, ⟨0, 23, true⟩, ⟨22, 23, true⟩]⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem targetOrdinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder targetOrder)) 4 :=
  ordinary_of_cover_and_tips targetOrder [⟨[0, 1, 2, 3, 4], [[0, 1, 2, 3, 4, 5, 6, 7, 8], [4, 1, 2, 3, 4, 5, 6, 7, 8], [4, 4, 2, 3, 4, 5, 6, 7, 8], [4, 4, 4, 3, 4, 5, 6, 7, 8], [4, 4, 4, 4, 4, 5, 6, 7, 8]]⟩, ⟨[0, 1, 2, 3, 5], [[0, 1, 2, 3, 4, 5, 6, 7, 8], [5, 1, 2, 3, 4, 5, 6, 7, 8], [5, 5, 2, 3, 4, 5, 6, 7, 8], [5, 5, 5, 3, 4, 5, 6, 7, 8], [5, 5, 5, 5, 4, 5, 6, 7, 8]]⟩, ⟨[0, 1, 2, 3, 6], [[0, 1, 2, 3, 4, 5, 6, 7, 8], [6, 1, 2, 3, 4, 5, 6, 7, 8], [6, 6, 2, 3, 4, 5, 6, 7, 8], [6, 6, 6, 3, 4, 5, 6, 7, 8], [6, 6, 6, 6, 4, 5, 6, 7, 8]]⟩, ⟨[0, 1, 2, 7, 8], [[0, 1, 2, 3, 4, 5, 6, 7, 8], [0, 8, 2, 3, 4, 5, 6, 7, 8], [0, 8, 7, 3, 4, 5, 6, 7, 8], [0, 8, 0, 3, 4, 5, 6, 0, 8], [8, 8, 8, 3, 4, 5, 6, 8, 8]]⟩] (by decide +kernel) (by decide +kernel)
    0 1 (by decide +kernel) tips (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)


theorem predecessor : HasAtlasProfile (ofRows sourceOrder mark) 4 2 4 1 := by
  have after := depthOne_of_cover targetOrder (by decide) (by decide) (by decide +kernel)
    targetOrdinary targetCover
  exact packMarkedProfile sourceOrder targetOrder mark (by decide) (0 : Fin 9)
    (paths_of_three_steps targetOrder 0 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) sourceProfile after

private def descriptor1 : DownUpDescriptor := ⟨31, 0⟩
private def expanded1 : Rows := appendDownUp 10 sourceRows descriptor1
private theorem expandedOrder1 : StrictOrder 11 expanded1 := orderCheck_sound (by decide +kernel)
private theorem expandedListed1 :
    expanded1 ∈ markedPaddingRows sourceRows (7 : Fin 10) 1 := by
  refine mem_markedPaddingRows_succ.mpr ⟨sourceRows, by simp [markedPaddingRows], descriptor1, ?_, rfl⟩
  exact (mem_markedBeatInsertionDescriptors_iff sourceOrder).mpr
    ⟨by unfold DownUpDescriptor.Admissible; decide +kernel, by decide +kernel⟩

private def descriptor2 : DownUpDescriptor := ⟨31, 0⟩
private def expanded2 : Rows := appendDownUp 11 expanded1 descriptor2
private theorem expandedOrder2 : StrictOrder 12 expanded2 := orderCheck_sound (by decide +kernel)
private theorem expandedListed2 :
    expanded2 ∈ markedPaddingRows sourceRows (7 : Fin 10) 2 := by
  refine mem_markedPaddingRows_succ.mpr ⟨expanded1, expandedListed1, descriptor2, ?_, rfl⟩
  exact (mem_markedBeatInsertionDescriptors_iff expandedOrder1).mpr
    ⟨by unfold DownUpDescriptor.Admissible; decide +kernel, by decide +kernel⟩

private def descriptor3 : DownUpDescriptor := ⟨31, 0⟩
private def expanded3 : Rows := appendDownUp 12 expanded2 descriptor3
private theorem expandedListed3 :
    expanded3 ∈ markedPaddingRows sourceRows (7 : Fin 10) 3 := by
  refine mem_markedPaddingRows_succ.mpr ⟨expanded2, expandedListed2, descriptor3, ?_, rfl⟩
  exact (mem_markedBeatInsertionDescriptors_iff expandedOrder2).mpr
    ⟨by unfold DownUpDescriptor.Admissible; decide +kernel, by decide +kernel⟩

theorem realized : ConnectedWeakTwoNonDiagonalProfileAt 13 4 2 4 1 :=
  endpoint_of_padded sourceOrder mark expandedListed3 (by decide) predecessor

#print axioms realized

end Model4
end FiniteTopology.MarkedOrder.R865EndpointSpectrum.LegacyLowTargets
