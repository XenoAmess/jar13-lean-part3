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

namespace From6To4Depth2

def rows0 : Rows := [1008, 1008, 240, 240, 0, 0, 0, 0, 0, 0]
def rows1 : Rows := [2032, 1008, 240, 240, 0, 0, 0, 0, 0, 0, 240]
def rows2 : Rows := [4080, 1008, 240, 240, 0, 0, 0, 0, 0, 0, 240, 784]
def targetRows : Rows := [504, 120, 120, 0, 0, 0, 0, 0, 0, 120, 392]
def order0 : StrictOrder 10 rows0 := orderCheck_sound (by decide +kernel)
def order1 : StrictOrder 11 rows1 := orderCheck_sound (by decide +kernel)
def order2 : StrictOrder 12 rows2 := orderCheck_sound (by decide +kernel)
def targetOrder : StrictOrder 11 targetRows := orderCheck_sound (by decide +kernel)
def sourceAnchors : Fin 6 → Fin 10 := ![4, 5, 6, 7, 8, 9]
def targetAnchors : Fin 4 → Fin 11 := ![3, 4, 5, 6]

private theorem seedOrdinary :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder order0)) 6 :=
  ordinary_of_cover_and_tips order0 [⟨[0, 1, 2, 3, 4], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9], [4, 4, 2, 3, 4, 5, 6, 7, 8, 9], [4, 4, 4, 3, 4, 5, 6, 7, 8, 9], [4, 4, 4, 4, 4, 5, 6, 7, 8, 9]]⟩, ⟨[0, 1, 2, 3, 5], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9], [5, 5, 5, 3, 4, 5, 6, 7, 8, 9], [5, 5, 5, 5, 4, 5, 6, 7, 8, 9]]⟩, ⟨[0, 1, 2, 3, 6], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9], [6, 6, 6, 3, 4, 5, 6, 7, 8, 9], [6, 6, 6, 6, 4, 5, 6, 7, 8, 9]]⟩, ⟨[0, 1, 2, 3, 7], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9], [7, 7, 2, 3, 4, 5, 6, 7, 8, 9], [7, 7, 7, 3, 4, 5, 6, 7, 8, 9], [7, 7, 7, 7, 4, 5, 6, 7, 8, 9]]⟩, ⟨[0, 1, 8], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9], [8, 8, 2, 3, 4, 5, 6, 7, 8, 9]]⟩, ⟨[0, 1, 9], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9], [9, 9, 2, 3, 4, 5, 6, 7, 8, 9]]⟩]
    (by decide +kernel) (by decide +kernel) 0 1 (by decide +kernel) sourceAnchors
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem targetOrdinary :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder targetOrder)) 4 :=
  ordinary_of_cover_and_tips targetOrder [⟨[0, 1, 2, 3, 9, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10], [3, 3, 3, 3, 4, 5, 6, 7, 8, 3, 10], [10, 10, 10, 10, 4, 5, 6, 7, 8, 10, 10]]⟩, ⟨[0, 1, 2, 4, 9], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 4, 4, 3, 4, 5, 6, 7, 8, 9, 10], [9, 9, 9, 3, 9, 5, 6, 7, 8, 9, 10]]⟩, ⟨[0, 1, 2, 5, 7, 9, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10], [0, 5, 5, 3, 4, 5, 6, 7, 8, 5, 10], [0, 0, 0, 3, 4, 0, 6, 7, 8, 0, 10], [7, 7, 7, 3, 4, 7, 6, 7, 8, 7, 10], [10, 10, 10, 3, 4, 10, 6, 10, 8, 10, 10]]⟩, ⟨[0, 1, 2, 6, 8, 9, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 6, 6, 3, 4, 5, 6, 7, 8, 9, 10], [0, 6, 6, 3, 4, 5, 6, 7, 8, 6, 10], [0, 0, 0, 3, 4, 5, 0, 7, 8, 0, 10], [8, 8, 8, 3, 4, 5, 8, 7, 8, 8, 10], [10, 10, 10, 3, 4, 5, 10, 7, 10, 10, 10]]⟩]
    (by decide +kernel) (by decide +kernel) 0 9 (by decide +kernel) targetAnchors
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem seedProfile : OrderCategoryDepthAt (CategoryOrder order0) 2 2 6 2 :=
  graphDepthTwo order0 (by decide) (by decide +kernel) seedOrdinary
    (0 : Fin 10) (by decide +kernel) (by decide +kernel)
    ({0, 1, 2, 3} : Finset (Fin 10)) ({4, 5, 6, 7} : Finset (Fin 10))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem targetProfile : OrderCategoryDepthAt (CategoryOrder targetOrder) 2 2 4 2 :=
  graphDepthTwo targetOrder (by decide) (by decide +kernel) targetOrdinary
    (0 : Fin 11) (by decide +kernel) (by decide +kernel)
    ({0, 1, 2, 9} : Finset (Fin 11)) ({3, 4, 5, 6} : Finset (Fin 11))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem predecessor : HasAtlasProfile (ofRows order2 0) 6 2 4 2 := by
  have e1 := addBeatProfile order1 order0 10 (by decide +kernel) (by decide +kernel) seedProfile
  have e2 := addBeatProfile order2 order1 11 (by decide +kernel) (by decide +kernel) e1
  exact packMarkedProfile order2 targetOrder 0 (by decide) (0 : Fin 11)
    (paths_of_three_steps targetOrder 0 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) e2 targetProfile

private def descriptor1 : DownUpDescriptor := ⟨3103, 0⟩
private def expanded1 : Rows := appendDownUp 12 rows2 descriptor1
private theorem expandedListed1 :
    expanded1 ∈ markedPaddingRows rows2 (0 : Fin 12) 1 := by
  refine mem_markedPaddingRows_succ.mpr ⟨rows2, by simp [markedPaddingRows], descriptor1, ?_, rfl⟩
  exact (mem_markedBeatInsertionDescriptors_iff order2).mpr
    ⟨by unfold DownUpDescriptor.Admissible; decide +kernel, by decide +kernel⟩

theorem realized : ConnectedWeakTwoNonDiagonalProfileAt 13 6 2 4 2 :=
  endpoint_of_padded order2 0 expandedListed1 (by decide) predecessor

#print axioms realized

end From6To4Depth2
end FiniteTopology.MarkedOrder.R865EndpointSpectrum.LegacyLowTargets
