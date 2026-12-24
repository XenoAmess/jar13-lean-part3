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

namespace From5To4Depth2

def rows0 : Rows := [496, 496, 240, 240, 0, 0, 0, 0, 0]
def rows1 : Rows := [1008, 496, 240, 240, 0, 0, 0, 0, 0, 240]
def rows2 : Rows := [2032, 496, 240, 240, 0, 0, 0, 0, 0, 240, 272]
def targetRows : Rows := [248, 120, 120, 0, 0, 0, 0, 0, 120, 136]
def order0 : StrictOrder 9 rows0 := orderCheck_sound (by decide +kernel)
def order1 : StrictOrder 10 rows1 := orderCheck_sound (by decide +kernel)
def order2 : StrictOrder 11 rows2 := orderCheck_sound (by decide +kernel)
def targetOrder : StrictOrder 10 targetRows := orderCheck_sound (by decide +kernel)
def sourceAnchors : Fin 5 → Fin 9 := ![4, 5, 6, 7, 8]
def targetAnchors : Fin 4 → Fin 10 := ![3, 4, 5, 6]

private theorem seedOrdinary :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder order0)) 5 :=
  ordinary_of_cover_and_tips order0 [⟨[0, 1, 2, 3, 4], [[0, 1, 2, 3, 4, 5, 6, 7, 8], [4, 1, 2, 3, 4, 5, 6, 7, 8], [4, 4, 2, 3, 4, 5, 6, 7, 8], [4, 4, 4, 3, 4, 5, 6, 7, 8], [4, 4, 4, 4, 4, 5, 6, 7, 8]]⟩, ⟨[0, 1, 2, 3, 5], [[0, 1, 2, 3, 4, 5, 6, 7, 8], [5, 1, 2, 3, 4, 5, 6, 7, 8], [5, 5, 2, 3, 4, 5, 6, 7, 8], [5, 5, 5, 3, 4, 5, 6, 7, 8], [5, 5, 5, 5, 4, 5, 6, 7, 8]]⟩, ⟨[0, 1, 2, 3, 6], [[0, 1, 2, 3, 4, 5, 6, 7, 8], [6, 1, 2, 3, 4, 5, 6, 7, 8], [6, 6, 2, 3, 4, 5, 6, 7, 8], [6, 6, 6, 3, 4, 5, 6, 7, 8], [6, 6, 6, 6, 4, 5, 6, 7, 8]]⟩, ⟨[0, 1, 2, 3, 7], [[0, 1, 2, 3, 4, 5, 6, 7, 8], [7, 1, 2, 3, 4, 5, 6, 7, 8], [7, 7, 2, 3, 4, 5, 6, 7, 8], [7, 7, 7, 3, 4, 5, 6, 7, 8], [7, 7, 7, 7, 4, 5, 6, 7, 8]]⟩, ⟨[0, 1, 8], [[0, 1, 2, 3, 4, 5, 6, 7, 8], [8, 1, 2, 3, 4, 5, 6, 7, 8], [8, 8, 2, 3, 4, 5, 6, 7, 8]]⟩]
    (by decide +kernel) (by decide +kernel) 0 1 (by decide +kernel) sourceAnchors
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem targetOrdinary :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder targetOrder)) 4 :=
  ordinary_of_cover_and_tips targetOrder [⟨[0, 1, 2, 3, 8, 9], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9], [3, 3, 3, 3, 4, 5, 6, 7, 3, 9], [9, 9, 9, 9, 4, 5, 6, 7, 9, 9]]⟩, ⟨[0, 1, 2, 4, 8], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9], [4, 4, 2, 3, 4, 5, 6, 7, 8, 9], [4, 4, 4, 3, 4, 5, 6, 7, 8, 9], [8, 8, 8, 3, 8, 5, 6, 7, 8, 9]]⟩, ⟨[0, 1, 2, 5, 8], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9], [5, 5, 5, 3, 4, 5, 6, 7, 8, 9], [8, 8, 8, 3, 4, 8, 6, 7, 8, 9]]⟩, ⟨[0, 1, 2, 6, 7, 8, 9], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9], [0, 6, 6, 3, 4, 5, 6, 7, 8, 9], [0, 6, 6, 3, 4, 5, 6, 7, 6, 9], [0, 0, 0, 3, 4, 5, 0, 7, 0, 9], [7, 7, 7, 3, 4, 5, 7, 7, 7, 9], [9, 9, 9, 3, 4, 5, 9, 9, 9, 9]]⟩]
    (by decide +kernel) (by decide +kernel) 0 8 (by decide +kernel) targetAnchors
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem seedProfile : OrderCategoryDepthAt (CategoryOrder order0) 2 2 5 2 :=
  graphDepthTwo order0 (by decide) (by decide +kernel) seedOrdinary
    (0 : Fin 9) (by decide +kernel) (by decide +kernel)
    ({0, 1, 2, 3} : Finset (Fin 9)) ({4, 5, 6, 7} : Finset (Fin 9))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem targetProfile : OrderCategoryDepthAt (CategoryOrder targetOrder) 2 2 4 2 :=
  graphDepthTwo targetOrder (by decide) (by decide +kernel) targetOrdinary
    (0 : Fin 10) (by decide +kernel) (by decide +kernel)
    ({0, 1, 2, 8} : Finset (Fin 10)) ({3, 4, 5, 6} : Finset (Fin 10))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem predecessor : HasAtlasProfile (ofRows order2 0) 5 2 4 2 := by
  have e1 := addBeatProfile order1 order0 9 (by decide +kernel) (by decide +kernel) seedProfile
  have e2 := addBeatProfile order2 order1 10 (by decide +kernel) (by decide +kernel) e1
  exact packMarkedProfile order2 targetOrder 0 (by decide) (0 : Fin 10)
    (paths_of_three_steps targetOrder 0 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) e2 targetProfile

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

theorem realized : ConnectedWeakTwoNonDiagonalProfileAt 13 5 2 4 2 :=
  endpoint_of_padded order2 0 expandedListed2 (by decide) predecessor

#print axioms realized

end From5To4Depth2
end FiniteTopology.MarkedOrder.R865EndpointSpectrum.LegacyLowTargets
