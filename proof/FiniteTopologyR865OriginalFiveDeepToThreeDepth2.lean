module

public import FiniteTopologyR865OriginalLowTargetSupport

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.LegacyLowTargets

open Topology

set_option maxHeartbeats 0
set_option maxRecDepth 95000

local instance {n : Nat} {r : Rows} (h : StrictOrder n r) : Fintype (CategoryOrder h) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (h : StrictOrder n r) : DecidableEq (CategoryOrder h) :=
  inferInstanceAs (DecidableEq (Fin n))

namespace Depth2

def rows0 : Rows := [992, 992, 224, 224, 224, 0, 0, 0, 0, 0]
def rows1 : Rows := [2016, 992, 224, 224, 224, 0, 0, 0, 0, 0, 224]
def rows2 : Rows := [4064, 992, 224, 224, 224, 0, 0, 0, 0, 0, 224, 288]
def rows3 : Rows := [8160, 992, 224, 224, 224, 0, 0, 0, 0, 0, 224, 288, 544]
def targetRows : Rows := [496, 112, 112, 112, 0, 0, 0, 0, 0, 112, 144, 272]
def order0 : StrictOrder 10 rows0 := orderCheck_sound (by decide +kernel)
def order1 : StrictOrder 11 rows1 := orderCheck_sound (by decide +kernel)
def order2 : StrictOrder 12 rows2 := orderCheck_sound (by decide +kernel)
def order3 : StrictOrder 13 rows3 := orderCheck_sound (by decide +kernel)
def targetOrder : StrictOrder 12 targetRows := orderCheck_sound (by decide +kernel)
def sourceAnchors : Fin 5 → Fin 10 := ![5, 6, 7, 8, 9]
def targetAnchors : Fin 3 → Fin 12 := ![4, 5, 6]

private theorem seedOrdinary :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder order0)) 5 :=
  ordinary_of_cover_and_tips order0 [⟨[0, 1, 2, 3, 4, 5], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9], [5, 5, 5, 3, 4, 5, 6, 7, 8, 9], [5, 5, 5, 5, 4, 5, 6, 7, 8, 9], [5, 5, 5, 5, 5, 5, 6, 7, 8, 9]]⟩, ⟨[0, 1, 2, 3, 4, 6], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9], [6, 6, 6, 3, 4, 5, 6, 7, 8, 9], [6, 6, 6, 6, 4, 5, 6, 7, 8, 9], [6, 6, 6, 6, 6, 5, 6, 7, 8, 9]]⟩, ⟨[0, 1, 2, 3, 4, 7], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9], [7, 7, 2, 3, 4, 5, 6, 7, 8, 9], [7, 7, 7, 3, 4, 5, 6, 7, 8, 9], [7, 7, 7, 7, 4, 5, 6, 7, 8, 9], [7, 7, 7, 7, 7, 5, 6, 7, 8, 9]]⟩, ⟨[0, 1, 8], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9], [8, 8, 2, 3, 4, 5, 6, 7, 8, 9]]⟩, ⟨[0, 1, 9], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9], [9, 9, 2, 3, 4, 5, 6, 7, 8, 9]]⟩]
    (by decide +kernel) (by decide +kernel) 0 1 (by decide +kernel) sourceAnchors
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem targetOrdinary :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder targetOrder)) 3 :=
  ordinary_of_cover_and_tips targetOrder [⟨[0, 1, 2, 3, 4, 9, 10, 11], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 4, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 4, 4, 4, 4, 5, 6, 7, 8, 9, 10, 11], [4, 4, 4, 4, 4, 5, 6, 7, 8, 4, 10, 11], [4, 4, 4, 4, 4, 5, 6, 7, 8, 4, 4, 11], [11, 11, 11, 11, 11, 5, 6, 7, 8, 11, 11, 11]]⟩, ⟨[0, 1, 2, 3, 5, 9], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 5, 5, 5, 4, 5, 6, 7, 8, 9, 10, 11], [9, 9, 9, 9, 4, 9, 6, 7, 8, 9, 10, 11]]⟩, ⟨[0, 1, 2, 3, 6, 7, 8, 9, 10, 11], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 6, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 6, 6, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 6, 6, 4, 5, 6, 7, 8, 6, 10, 11], [0, 0, 0, 0, 4, 5, 0, 7, 8, 0, 10, 11], [0, 0, 0, 0, 4, 5, 0, 7, 8, 0, 7, 11], [0, 0, 0, 0, 4, 5, 0, 0, 8, 0, 0, 11], [8, 8, 8, 8, 4, 5, 8, 8, 8, 8, 8, 11], [11, 11, 11, 11, 4, 5, 11, 11, 11, 11, 11, 11]]⟩]
    (by decide +kernel) (by decide +kernel) 0 9 (by decide +kernel) targetAnchors
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem seedProfile : OrderCategoryDepthAt (CategoryOrder order0) 2 2 5 2 :=
  graphDepthTwo order0 (by decide) (by decide +kernel) seedOrdinary
    (0 : Fin 10) (by decide +kernel) (by decide +kernel)
    ({0, 1, 2, 3, 4} : Finset (Fin 10)) ({5, 6, 7} : Finset (Fin 10))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem targetProfile : OrderCategoryDepthAt (CategoryOrder targetOrder) 2 2 3 2 :=
  graphDepthTwo targetOrder (by decide) (by decide +kernel) targetOrdinary
    (0 : Fin 12) (by decide +kernel) (by decide +kernel)
    ({0, 1, 2, 3, 9} : Finset (Fin 12)) ({4, 5, 6} : Finset (Fin 12))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem transition : ConnectedWeakTwoNonDiagonalProfileAt 13 5 2 3 2 := by
  have e1 := addBeatProfile order1 order0 10 (by decide +kernel) (by decide +kernel) seedProfile
  have e2 := addBeatProfile order2 order1 11 (by decide +kernel) (by decide +kernel) e1
  have e3 := addBeatProfile order3 order2 12 (by decide +kernel) (by decide +kernel) e2
  exact packMarked order3 targetOrder 0 (by decide) (0 : Fin 12)
    (paths_of_three_steps targetOrder 0 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) e3 targetProfile

#print axioms transition

end Depth2
end FiniteTopology.MarkedOrder.R865EndpointSpectrum.LegacyLowTargets
