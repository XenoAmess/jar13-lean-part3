module

public import FiniteTopologyR865OriginalLowTargetPadding

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.LegacyLowTargets

open Topology

set_option maxHeartbeats 0
set_option maxRecDepth 95000

local instance {n : Nat} {r : Rows} (h : StrictOrder n r) : Fintype (CategoryOrder h) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (h : StrictOrder n r) : DecidableEq (CategoryOrder h) :=
  inferInstanceAs (DecidableEq (Fin n))

namespace From5To4Depth1

def rows0 : Rows := [496, 496, 240, 304, 0, 0, 0, 0, 0]
def rows1 : Rows := [1008, 496, 240, 304, 0, 0, 0, 0, 0, 240]
def rows2 : Rows := [2032, 496, 240, 304, 0, 0, 0, 0, 0, 240, 272]
def targetRows : Rows := [248, 120, 152, 0, 0, 0, 0, 0, 120, 136]
def order0 : StrictOrder 9 rows0 := orderCheck_sound (by decide +kernel)
def order1 : StrictOrder 10 rows1 := orderCheck_sound (by decide +kernel)
def order2 : StrictOrder 11 rows2 := orderCheck_sound (by decide +kernel)
def targetOrder : StrictOrder 10 targetRows := orderCheck_sound (by decide +kernel)
def sourceAnchors : Fin 5 → Fin 9 := ![4, 5, 6, 7, 8]
def targetAnchors : Fin 4 → Fin 10 := ![3, 4, 5, 6]

private theorem seedShort :
    ∀ x y z : Fin 9, strict rows0 x y = true → strict rows0 y z = true → False :=
  by decide +kernel

private theorem targetShort :
    ∀ x y z : Fin 10, strict targetRows x y = true → strict targetRows y z = true → False :=
  by decide +kernel

private theorem seedOrdinary :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder order0)) 5 :=
  ordinary_by_pairs order0 seedShort sourceAnchors (by decide +kernel) (by decide +kernel)
    [⟨[0, 1, 2, 3, 4], [[0, 1, 2, 3, 4, 5, 6, 7, 8], [4, 1, 2, 3, 4, 5, 6, 7, 8], [4, 4, 2, 3, 4, 5, 6, 7, 8], [4, 4, 4, 3, 4, 5, 6, 7, 8], [4, 4, 4, 4, 4, 5, 6, 7, 8]]⟩, ⟨[0, 1, 2, 3, 5], [[0, 1, 2, 3, 4, 5, 6, 7, 8], [5, 1, 2, 3, 4, 5, 6, 7, 8], [5, 5, 2, 3, 4, 5, 6, 7, 8], [5, 5, 5, 3, 4, 5, 6, 7, 8], [5, 5, 5, 5, 4, 5, 6, 7, 8]]⟩, ⟨[0, 1, 2, 6], [[0, 1, 2, 3, 4, 5, 6, 7, 8], [6, 1, 2, 3, 4, 5, 6, 7, 8], [6, 6, 2, 3, 4, 5, 6, 7, 8], [6, 6, 6, 3, 4, 5, 6, 7, 8]]⟩, ⟨[0, 1, 2, 7], [[0, 1, 2, 3, 4, 5, 6, 7, 8], [7, 1, 2, 3, 4, 5, 6, 7, 8], [7, 7, 2, 3, 4, 5, 6, 7, 8], [7, 7, 7, 3, 4, 5, 6, 7, 8]]⟩, ⟨[0, 1, 3, 8], [[0, 1, 2, 3, 4, 5, 6, 7, 8], [8, 1, 2, 3, 4, 5, 6, 7, 8], [8, 8, 2, 3, 4, 5, 6, 7, 8], [8, 8, 2, 8, 4, 5, 6, 7, 8]]⟩] (by decide +kernel) (by decide +kernel)

private theorem targetOrdinary :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder targetOrder)) 4 :=
  ordinary_by_pairs targetOrder targetShort targetAnchors (by decide +kernel) (by decide +kernel)
    [⟨[0, 1, 2, 3, 8, 9], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9], [3, 3, 3, 3, 4, 5, 6, 7, 3, 9], [9, 9, 9, 9, 4, 5, 6, 7, 9, 9]]⟩, ⟨[0, 1, 2, 4, 8], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9], [4, 4, 2, 3, 4, 5, 6, 7, 8, 9], [4, 4, 4, 3, 4, 5, 6, 7, 8, 9], [8, 8, 8, 3, 8, 5, 6, 7, 8, 9]]⟩, ⟨[0, 1, 5, 8], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9], [8, 8, 2, 3, 4, 8, 6, 7, 8, 9]]⟩, ⟨[0, 1, 2, 6, 7, 8, 9], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9], [0, 6, 7, 3, 4, 5, 6, 7, 8, 9], [0, 6, 7, 3, 4, 5, 6, 7, 6, 9], [0, 0, 7, 3, 4, 5, 0, 7, 0, 9], [7, 7, 7, 3, 4, 5, 7, 7, 7, 9], [9, 9, 9, 3, 4, 5, 9, 9, 9, 9]]⟩] (by decide +kernel) (by decide +kernel)

private theorem seedProfile : OrderCategoryDepthAt (CategoryOrder order0) 2 2 5 2 :=
  graphDepthTwoWhole order0 (by decide) (by decide +kernel) seedOrdinary
    (0 : Fin 9) (by decide +kernel) seedShort (by decide +kernel)

private theorem targetCover :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder targetOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound targetOrder
    (faces := [1, 2, 4, 8, 9, 10, 12, 16, 17, 18, 20, 32, 33, 34, 64, 65, 66, 128, 129, 132, 256, 264, 272, 288, 320, 512, 520, 640]) (sd := [299280, 74272, 525376, 69206128, 0, 0, 0, 4196096, 0, 0, 0, 8400896, 0, 0, 16875520, 0, 0, 135004160, 0, 0, 31457280, 0, 0, 0, 0, 201326592, 0, 0])
    (a := ⟨[9, 20, 34, 65, 66, 129, 264, 272, 640], [⟨2, 10, true⟩, ⟨10, 7, false⟩, ⟨7, 22, true⟩, ⟨11, 13, true⟩, ⟨13, 1, false⟩, ⟨1, 16, true⟩, ⟨16, 14, false⟩, ⟨14, 15, true⟩, ⟨15, 0, false⟩, ⟨22, 20, false⟩, ⟨20, 21, true⟩, ⟨21, 3, false⟩, ⟨3, 4, true⟩, ⟨4, 0, false⟩, ⟨0, 18, true⟩, ⟨18, 17, false⟩, ⟨17, 27, true⟩, ⟨25, 27, true⟩]⟩) (b := ⟨[10, 12, 17, 18, 33, 132, 288, 320, 520], [⟨14, 24, true⟩, ⟨17, 19, true⟩, ⟨19, 2, false⟩, ⟨2, 6, true⟩, ⟨6, 3, false⟩, ⟨24, 20, false⟩, ⟨20, 23, true⟩, ⟨23, 11, false⟩, ⟨11, 12, true⟩, ⟨12, 0, false⟩, ⟨0, 8, true⟩, ⟨8, 7, false⟩, ⟨7, 9, true⟩, ⟨9, 1, false⟩, ⟨1, 5, true⟩, ⟨5, 3, false⟩, ⟨3, 26, true⟩, ⟨25, 26, true⟩]⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem predecessor : HasAtlasProfile (ofRows order2 0) 5 2 4 1 := by
  have e1 := addBeatProfile order1 order0 9 (by decide +kernel) (by decide +kernel) seedProfile
  have e2 := addBeatProfile order2 order1 10 (by decide +kernel) (by decide +kernel) e1
  have after := depthOne_of_cover targetOrder (by decide) (by decide) (by decide +kernel)
    targetOrdinary targetCover
  exact packMarkedProfile order2 targetOrder 0 (by decide) (0 : Fin 10)
    (paths_of_three_steps targetOrder 0 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) e2 after

private def descriptor1 : DownUpDescriptor := ⟨1567, 0⟩
private def expanded1 : Rows := appendDownUp 11 rows2 descriptor1
private theorem expandedOrder1 : StrictOrder 12 expanded1 := orderCheck_sound (by decide +kernel)
private theorem expandedListed1 :
    expanded1 ∈ markedPaddingRows rows2 (0 : Fin 11) 1 := by
  refine mem_markedPaddingRows_succ.mpr ⟨rows2, by simp [markedPaddingRows], descriptor1, ?_, rfl⟩
  exact (mem_markedBeatInsertionDescriptors_iff order2).mpr
    ⟨by unfold DownUpDescriptor.Admissible; decide +kernel, by decide +kernel⟩

private def descriptor2 : DownUpDescriptor := ⟨1567, 0⟩
private def expanded2 : Rows := appendDownUp 12 expanded1 descriptor2
private theorem expandedListed2 :
    expanded2 ∈ markedPaddingRows rows2 (0 : Fin 11) 2 := by
  refine mem_markedPaddingRows_succ.mpr ⟨expanded1, expandedListed1, descriptor2, ?_, rfl⟩
  exact (mem_markedBeatInsertionDescriptors_iff expandedOrder1).mpr
    ⟨by unfold DownUpDescriptor.Admissible; decide +kernel, by decide +kernel⟩

theorem realized : ConnectedWeakTwoNonDiagonalProfileAt 13 5 2 4 1 :=
  endpoint_of_padded order2 0 expandedListed2 (by decide) predecessor

#print axioms realized

end From5To4Depth1
end FiniteTopology.MarkedOrder.R865EndpointSpectrum.LegacyLowTargets
