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

namespace From6To4Depth1

def rows0 : Rows := [1008, 1008, 240, 304, 0, 0, 0, 0, 0, 0]
def rows1 : Rows := [2032, 1008, 240, 304, 0, 0, 0, 0, 0, 0, 240]
def rows2 : Rows := [4080, 1008, 240, 304, 0, 0, 0, 0, 0, 0, 240, 784]
def targetRows : Rows := [504, 120, 152, 0, 0, 0, 0, 0, 0, 120, 392]
def order0 : StrictOrder 10 rows0 := orderCheck_sound (by decide +kernel)
def order1 : StrictOrder 11 rows1 := orderCheck_sound (by decide +kernel)
def order2 : StrictOrder 12 rows2 := orderCheck_sound (by decide +kernel)
def targetOrder : StrictOrder 11 targetRows := orderCheck_sound (by decide +kernel)
def sourceAnchors : Fin 6 → Fin 10 := ![4, 5, 6, 7, 8, 9]
def targetAnchors : Fin 4 → Fin 11 := ![3, 4, 5, 6]

private theorem seedShort :
    ∀ x y z : Fin 10, strict rows0 x y = true → strict rows0 y z = true → False :=
  by decide +kernel

private theorem targetShort :
    ∀ x y z : Fin 11, strict targetRows x y = true → strict targetRows y z = true → False :=
  by decide +kernel

private theorem seedOrdinary :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder order0)) 6 :=
  ordinary_by_pairs order0 seedShort sourceAnchors (by decide +kernel) (by decide +kernel)
    [⟨[0, 1, 2, 3, 4], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9], [4, 4, 2, 3, 4, 5, 6, 7, 8, 9], [4, 4, 4, 3, 4, 5, 6, 7, 8, 9], [4, 4, 4, 4, 4, 5, 6, 7, 8, 9]]⟩, ⟨[0, 1, 2, 3, 5], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9], [5, 5, 5, 3, 4, 5, 6, 7, 8, 9], [5, 5, 5, 5, 4, 5, 6, 7, 8, 9]]⟩, ⟨[0, 1, 2, 6], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9], [6, 6, 6, 3, 4, 5, 6, 7, 8, 9]]⟩, ⟨[0, 1, 2, 7], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9], [7, 7, 2, 3, 4, 5, 6, 7, 8, 9], [7, 7, 7, 3, 4, 5, 6, 7, 8, 9]]⟩, ⟨[0, 1, 3, 8], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9], [8, 8, 2, 3, 4, 5, 6, 7, 8, 9], [8, 8, 2, 8, 4, 5, 6, 7, 8, 9]]⟩, ⟨[0, 1, 9], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9], [9, 9, 2, 3, 4, 5, 6, 7, 8, 9]]⟩] (by decide +kernel) (by decide +kernel)

private theorem targetOrdinary :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder targetOrder)) 4 :=
  ordinary_by_pairs targetOrder targetShort targetAnchors (by decide +kernel) (by decide +kernel)
    [⟨[0, 1, 2, 3, 9, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10], [3, 3, 3, 3, 4, 5, 6, 7, 8, 3, 10], [10, 10, 10, 10, 4, 5, 6, 7, 8, 10, 10]]⟩, ⟨[0, 1, 2, 4, 9], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 4, 4, 3, 4, 5, 6, 7, 8, 9, 10], [9, 9, 9, 3, 9, 5, 6, 7, 8, 9, 10]]⟩, ⟨[0, 1, 2, 5, 7, 9, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 5, 7, 3, 4, 5, 6, 7, 8, 9, 10], [0, 5, 7, 3, 4, 5, 6, 7, 8, 5, 10], [0, 0, 7, 3, 4, 0, 6, 7, 8, 0, 10], [7, 7, 7, 3, 4, 7, 6, 7, 8, 7, 10], [10, 10, 10, 3, 4, 10, 6, 10, 8, 10, 10]]⟩, ⟨[0, 1, 6, 8, 9, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 6, 2, 3, 4, 5, 6, 7, 8, 6, 10], [0, 0, 2, 3, 4, 5, 0, 7, 8, 0, 10], [8, 8, 2, 3, 4, 5, 8, 7, 8, 8, 10], [10, 10, 2, 3, 4, 5, 10, 7, 10, 10, 10]]⟩] (by decide +kernel) (by decide +kernel)

private theorem seedProfile : OrderCategoryDepthAt (CategoryOrder order0) 2 2 6 2 :=
  graphDepthTwoWhole order0 (by decide) (by decide +kernel) seedOrdinary
    (0 : Fin 10) (by decide +kernel) seedShort (by decide +kernel)

private theorem targetCover :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder targetOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound targetOrder
    (faces := [1, 2, 4, 8, 9, 10, 12, 16, 17, 18, 20, 32, 33, 34, 64, 65, 66, 128, 129, 132, 256, 257, 512, 520, 528, 544, 576, 1024, 1032, 1152, 1280]) (sd := [2396432, 74272, 525376, 276824176, 0, 0, 0, 16779008, 0, 0, 0, 33566720, 0, 0, 67207168, 0, 0, 537657344, 0, 0, 1075838976, 0, 125829120, 0, 0, 0, 0, 1879048192, 0, 0, 0])
    (a := ⟨[9, 12, 18, 34, 65, 132, 257, 520, 528, 1032], [⟨11, 13, true⟩, ⟨13, 1, false⟩, ⟨1, 9, true⟩, ⟨9, 7, false⟩, ⟨7, 24, true⟩, ⟨14, 15, true⟩, ⟨15, 0, false⟩, ⟨17, 19, true⟩, ⟨19, 2, false⟩, ⟨2, 6, true⟩, ⟨6, 3, false⟩, ⟨20, 21, true⟩, ⟨21, 0, false⟩, ⟨0, 4, true⟩, ⟨4, 3, false⟩, ⟨24, 22, false⟩, ⟨22, 23, true⟩, ⟨23, 3, false⟩, ⟨3, 28, true⟩, ⟨27, 28, true⟩]⟩) (b := ⟨[10, 17, 20, 33, 66, 129, 544, 576, 1152, 1280], [⟨2, 10, true⟩, ⟨3, 5, true⟩, ⟨5, 1, false⟩, ⟨1, 16, true⟩, ⟨10, 7, false⟩, ⟨7, 8, true⟩, ⟨8, 0, false⟩, ⟨16, 14, false⟩, ⟨14, 26, true⟩, ⟨20, 30, true⟩, ⟨26, 22, false⟩, ⟨22, 25, true⟩, ⟨25, 11, false⟩, ⟨11, 12, true⟩, ⟨12, 0, false⟩, ⟨0, 18, true⟩, ⟨18, 17, false⟩, ⟨17, 29, true⟩, ⟨29, 27, false⟩, ⟨27, 30, true⟩]⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem predecessor : HasAtlasProfile (ofRows order2 0) 6 2 4 1 := by
  have e1 := addBeatProfile order1 order0 10 (by decide +kernel) (by decide +kernel) seedProfile
  have e2 := addBeatProfile order2 order1 11 (by decide +kernel) (by decide +kernel) e1
  have after := depthOne_of_cover targetOrder (by decide) (by decide) (by decide +kernel)
    targetOrdinary targetCover
  exact packMarkedProfile order2 targetOrder 0 (by decide) (0 : Fin 11)
    (paths_of_three_steps targetOrder 0 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) e2 after

private def descriptor1 : DownUpDescriptor := ⟨3103, 0⟩
private def expanded1 : Rows := appendDownUp 12 rows2 descriptor1
private theorem expandedListed1 :
    expanded1 ∈ markedPaddingRows rows2 (0 : Fin 12) 1 := by
  refine mem_markedPaddingRows_succ.mpr ⟨rows2, by simp [markedPaddingRows], descriptor1, ?_, rfl⟩
  exact (mem_markedBeatInsertionDescriptors_iff order2).mpr
    ⟨by unfold DownUpDescriptor.Admissible; decide +kernel, by decide +kernel⟩

theorem realized : ConnectedWeakTwoNonDiagonalProfileAt 13 6 2 4 1 :=
  endpoint_of_padded order2 0 expandedListed1 (by decide) predecessor

#print axioms realized

end From6To4Depth1
end FiniteTopology.MarkedOrder.R865EndpointSpectrum.LegacyLowTargets
