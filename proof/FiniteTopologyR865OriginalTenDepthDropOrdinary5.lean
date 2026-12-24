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

namespace Model5

def sourceRows : Rows := [248, 248, 1016, 0, 0, 0, 0, 0, 136, 120]
def intermediateRows : Rows := [248, 248, 504, 0, 0, 0, 0, 0, 136]
def targetRows : Rows := [124, 124, 0, 0, 0, 0, 0, 68, 60]
def sourceOrder : StrictOrder 10 sourceRows := orderCheck_sound (by decide +kernel)
def intermediateOrder : StrictOrder 9 intermediateRows := orderCheck_sound (by decide +kernel)
def targetOrder : StrictOrder 9 targetRows := orderCheck_sound (by decide +kernel)
def mark : Fin 10 := 2
def tips : Fin 5 → Fin 9 := ![2, 3, 4, 5, 6]


def seedRows : Rows := [248, 248, 248, 0, 0, 0, 0, 0]
theorem seedOrder : StrictOrder 8 seedRows := orderCheck_sound (by decide +kernel)

private def seedTips : Fin 5 → Fin 8 := ![3, 4, 5, 6, 7]
private def seedPieces : List CategoricalPiece := [⟨[0, 1, 2, 3], [[0, 1, 2, 3, 4, 5, 6, 7], [3, 3, 3, 3, 3, 3, 3, 3]]⟩, ⟨[0, 1, 2, 4], [[0, 1, 2, 3, 4, 5, 6, 7], [4, 4, 4, 4, 4, 4, 4, 4]]⟩, ⟨[0, 1, 2, 5], [[0, 1, 2, 3, 4, 5, 6, 7], [5, 5, 5, 5, 5, 5, 5, 5]]⟩, ⟨[0, 1, 2, 6], [[0, 1, 2, 3, 4, 5, 6, 7], [6, 6, 6, 6, 6, 6, 6, 6]]⟩, ⟨[0, 1, 2, 7], [[0, 1, 2, 3, 4, 5, 6, 7], [7, 7, 7, 7, 7, 7, 7, 7]]⟩]

private theorem seedOrdinary :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder seedOrder)) 5 :=
  TwelveDeepSevenEndpoints.ordinary_of_height_one_clique seedOrder seedTips
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkCategoricalPieces_sound seedOrder (pieces := seedPieces) (by decide +kernel))

private theorem seedProfile : OrderCategoryDepthAt (CategoryOrder seedOrder) 2 2 5 2 :=
  graphDepthTwoWhole seedOrder (by decide) (by decide +kernel) seedOrdinary 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder sourceOrder) 2 2 5 2 := by
  have ninth := addBeatProfile intermediateOrder seedOrder 8
    (by decide +kernel) (by decide +kernel) seedProfile
  exact addBeatProfile sourceOrder intermediateOrder 9
    (by decide +kernel) (by decide +kernel) ninth

theorem targetCover :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder targetOrder) 1)) 2 := by
  exact checkFirstSubdivisionBeatCover_sound targetOrder
    (faces := [1, 2, 4, 5, 6, 8, 9, 10, 16, 17, 18, 32, 33, 34, 64, 65, 66, 128, 132, 192, 256, 260, 264, 272, 288]) (sd := [37448, 74896, 2359320, 0, 0, 4194496, 0, 0, 8390144, 0, 0, 16789504, 0, 0, 622592, 0, 0, 786432, 0, 0, 31457280, 0, 0, 0, 0]) (a := ⟨[5, 9, 10, 18, 65, 192, 260, 288], [⟨8, 10, true⟩, ⟨10, 1, false⟩, ⟨1, 7, true⟩, ⟨7, 5, false⟩, ⟨5, 6, true⟩, ⟨6, 0, false⟩, ⟨11, 24, true⟩, ⟨17, 19, true⟩, ⟨19, 14, false⟩, ⟨14, 15, true⟩, ⟨15, 0, false⟩, ⟨0, 3, true⟩, ⟨3, 2, false⟩, ⟨2, 21, true⟩, ⟨21, 20, false⟩, ⟨20, 24, true⟩]⟩) (b := ⟨[6, 17, 33, 34, 66, 132, 264, 272], [⟨5, 22, true⟩, ⟨14, 16, true⟩, ⟨16, 1, false⟩, ⟨17, 18, true⟩, ⟨18, 2, false⟩, ⟨2, 4, true⟩, ⟨4, 1, false⟩, ⟨1, 13, true⟩, ⟨13, 11, false⟩, ⟨11, 12, true⟩, ⟨12, 0, false⟩, ⟨0, 9, true⟩, ⟨9, 8, false⟩, ⟨8, 23, true⟩, ⟨22, 20, false⟩, ⟨20, 23, true⟩]⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem targetOrdinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder targetOrder)) 5 :=
  ordinary_of_cover_and_tips targetOrder [⟨[0, 1, 2, 7, 8], [[0, 1, 2, 3, 4, 5, 6, 7, 8], [2, 1, 2, 3, 4, 5, 6, 7, 8], [2, 2, 2, 3, 4, 5, 6, 7, 8], [2, 2, 2, 3, 4, 5, 6, 2, 8], [8, 8, 8, 3, 4, 5, 6, 8, 8]]⟩, ⟨[0, 1, 3, 8], [[0, 1, 2, 3, 4, 5, 6, 7, 8], [3, 1, 2, 3, 4, 5, 6, 7, 8], [3, 3, 2, 3, 4, 5, 6, 7, 8], [8, 8, 2, 8, 4, 5, 6, 7, 8]]⟩, ⟨[0, 1, 4, 8], [[0, 1, 2, 3, 4, 5, 6, 7, 8], [4, 1, 2, 3, 4, 5, 6, 7, 8], [4, 4, 2, 3, 4, 5, 6, 7, 8], [8, 8, 2, 3, 8, 5, 6, 7, 8]]⟩, ⟨[0, 1, 5, 8], [[0, 1, 2, 3, 4, 5, 6, 7, 8], [5, 1, 2, 3, 4, 5, 6, 7, 8], [5, 5, 2, 3, 4, 5, 6, 7, 8], [8, 8, 2, 3, 4, 8, 6, 7, 8]]⟩, ⟨[0, 1, 6, 7], [[0, 1, 2, 3, 4, 5, 6, 7, 8], [6, 1, 2, 3, 4, 5, 6, 7, 8], [6, 6, 2, 3, 4, 5, 6, 7, 8], [7, 7, 2, 3, 4, 5, 7, 7, 8]]⟩] (by decide +kernel) (by decide +kernel)
    0 1 (by decide +kernel) tips (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)


theorem predecessor : HasAtlasProfile (ofRows sourceOrder mark) 5 2 5 1 := by
  have after := depthOne_of_cover targetOrder (by decide) (by decide) (by decide +kernel)
    targetOrdinary targetCover
  exact packMarkedProfile sourceOrder targetOrder mark (by decide) (0 : Fin 9)
    (paths_of_three_steps targetOrder 0 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) sourceProfile after

private def descriptor1 : DownUpDescriptor := ⟨783, 0⟩
private def expanded1 : Rows := appendDownUp 10 sourceRows descriptor1
private theorem expandedOrder1 : StrictOrder 11 expanded1 := orderCheck_sound (by decide +kernel)
private theorem expandedListed1 :
    expanded1 ∈ markedPaddingRows sourceRows (2 : Fin 10) 1 := by
  refine mem_markedPaddingRows_succ.mpr ⟨sourceRows, by simp [markedPaddingRows], descriptor1, ?_, rfl⟩
  exact (mem_markedBeatInsertionDescriptors_iff sourceOrder).mpr
    ⟨by unfold DownUpDescriptor.Admissible; decide +kernel, by decide +kernel⟩

private def descriptor2 : DownUpDescriptor := ⟨783, 0⟩
private def expanded2 : Rows := appendDownUp 11 expanded1 descriptor2
private theorem expandedOrder2 : StrictOrder 12 expanded2 := orderCheck_sound (by decide +kernel)
private theorem expandedListed2 :
    expanded2 ∈ markedPaddingRows sourceRows (2 : Fin 10) 2 := by
  refine mem_markedPaddingRows_succ.mpr ⟨expanded1, expandedListed1, descriptor2, ?_, rfl⟩
  exact (mem_markedBeatInsertionDescriptors_iff expandedOrder1).mpr
    ⟨by unfold DownUpDescriptor.Admissible; decide +kernel, by decide +kernel⟩

private def descriptor3 : DownUpDescriptor := ⟨783, 0⟩
private def expanded3 : Rows := appendDownUp 12 expanded2 descriptor3
private theorem expandedListed3 :
    expanded3 ∈ markedPaddingRows sourceRows (2 : Fin 10) 3 := by
  refine mem_markedPaddingRows_succ.mpr ⟨expanded2, expandedListed2, descriptor3, ?_, rfl⟩
  exact (mem_markedBeatInsertionDescriptors_iff expandedOrder2).mpr
    ⟨by unfold DownUpDescriptor.Admissible; decide +kernel, by decide +kernel⟩

theorem realized : ConnectedWeakTwoNonDiagonalProfileAt 13 5 2 5 1 :=
  endpoint_of_padded sourceOrder mark expandedListed3 (by decide) predecessor

#print axioms realized

end Model5
end FiniteTopology.MarkedOrder.R865EndpointSpectrum.LegacyLowTargets
