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

namespace Depth1

def rows0 : Rows := [992, 992, 224, 224, 352, 0, 0, 0, 0, 0]
def rows1 : Rows := [2016, 992, 224, 224, 352, 0, 0, 0, 0, 0, 224]
def rows2 : Rows := [4064, 992, 224, 224, 352, 0, 0, 0, 0, 0, 224, 288]
def rows3 : Rows := [8160, 992, 224, 224, 352, 0, 0, 0, 0, 0, 224, 288, 544]
def targetRows : Rows := [496, 112, 112, 176, 0, 0, 0, 0, 0, 112, 144, 272]
def order0 : StrictOrder 10 rows0 := orderCheck_sound (by decide +kernel)
def order1 : StrictOrder 11 rows1 := orderCheck_sound (by decide +kernel)
def order2 : StrictOrder 12 rows2 := orderCheck_sound (by decide +kernel)
def order3 : StrictOrder 13 rows3 := orderCheck_sound (by decide +kernel)
def targetOrder : StrictOrder 12 targetRows := orderCheck_sound (by decide +kernel)
def sourceAnchors : Fin 5 → Fin 10 := ![5, 6, 7, 8, 9]
def targetAnchors : Fin 3 → Fin 12 := ![4, 5, 6]

private theorem seedShort :
    ∀ x y z : Fin 10, strict rows0 x y = true → strict rows0 y z = true → False :=
  by decide +kernel

private theorem targetShort :
    ∀ x y z : Fin 12, strict targetRows x y = true → strict targetRows y z = true → False :=
  by decide +kernel

private theorem seedOrdinary :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder order0)) 5 :=
  ordinary_by_pairs order0 seedShort sourceAnchors (by decide +kernel) (by decide +kernel)
    [⟨[0, 1, 2, 3, 4, 5], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9], [5, 5, 5, 3, 4, 5, 6, 7, 8, 9], [5, 5, 5, 5, 4, 5, 6, 7, 8, 9], [5, 5, 5, 5, 5, 5, 6, 7, 8, 9]]⟩, ⟨[0, 1, 2, 3, 4, 6], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9], [6, 6, 6, 3, 4, 5, 6, 7, 8, 9], [6, 6, 6, 6, 4, 5, 6, 7, 8, 9], [6, 6, 6, 6, 6, 5, 6, 7, 8, 9]]⟩, ⟨[0, 1, 2, 3, 7], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9], [7, 7, 2, 3, 4, 5, 6, 7, 8, 9], [7, 7, 7, 3, 4, 5, 6, 7, 8, 9], [7, 7, 7, 7, 4, 5, 6, 7, 8, 9]]⟩, ⟨[0, 1, 4, 8], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9], [8, 8, 2, 3, 4, 5, 6, 7, 8, 9], [8, 8, 2, 3, 8, 5, 6, 7, 8, 9]]⟩, ⟨[0, 1, 9], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9], [9, 9, 2, 3, 4, 5, 6, 7, 8, 9]]⟩] (by decide +kernel) (by decide +kernel)

private theorem targetOrdinary :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder targetOrder)) 3 :=
  ordinary_by_pairs targetOrder targetShort targetAnchors (by decide +kernel) (by decide +kernel)
    [⟨[0, 1, 2, 3, 4, 9, 10, 11], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 4, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 4, 4, 4, 4, 5, 6, 7, 8, 9, 10, 11], [4, 4, 4, 4, 4, 5, 6, 7, 8, 4, 10, 11], [4, 4, 4, 4, 4, 5, 6, 7, 8, 4, 4, 11], [11, 11, 11, 11, 11, 5, 6, 7, 8, 11, 11, 11]]⟩, ⟨[0, 1, 2, 3, 5, 9], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 5, 5, 5, 4, 5, 6, 7, 8, 9, 10, 11], [9, 9, 9, 9, 4, 9, 6, 7, 8, 9, 10, 11]]⟩, ⟨[0, 1, 2, 3, 6, 7, 8, 9, 10, 11], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 6, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 6, 7, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 6, 7, 4, 5, 6, 7, 8, 6, 10, 11], [0, 0, 0, 7, 4, 5, 0, 7, 8, 0, 10, 11], [0, 0, 0, 7, 4, 5, 0, 7, 8, 0, 7, 11], [0, 0, 0, 0, 4, 5, 0, 0, 8, 0, 0, 11], [8, 8, 8, 8, 4, 5, 8, 8, 8, 8, 8, 11], [11, 11, 11, 11, 4, 5, 11, 11, 11, 11, 11, 11]]⟩] (by decide +kernel) (by decide +kernel)

private theorem seedProfile : OrderCategoryDepthAt (CategoryOrder order0) 2 2 5 2 :=
  graphDepthTwoWhole order0 (by decide) (by decide +kernel) seedOrdinary
    (0 : Fin 10) (by decide +kernel) seedShort (by decide +kernel)

private theorem targetCover :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder targetOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound targetOrder
    (faces := [1, 2, 4, 8, 16, 17, 18, 20, 24, 32, 33, 34, 36, 40, 64, 65, 66, 68, 128, 129, 136, 256, 257, 512, 528, 544, 576, 1024, 1040, 1152, 2048, 2064, 2304]) (sd := [4752416, 67648, 135296, 1057024, 2432696800, 0, 0, 0, 0, 33569792, 0, 0, 0, 0, 67338240, 0, 0, 0, 538443776, 0, 0, 4299161600, 0, 117440512, 0, 0, 0, 805306368, 0, 0, 6442450944, 0, 0])
    (a := ⟨[17, 18, 33, 36, 40, 136, 257, 544, 576, 1040], [⟨1, 6, true⟩, ⟨2, 12, true⟩, ⟨6, 4, false⟩, ⟨12, 9, false⟩, ⟨14, 26, true⟩, ⟨18, 20, true⟩, ⟨20, 3, false⟩, ⟨3, 13, true⟩, ⟨13, 9, false⟩, ⟨21, 22, true⟩, ⟨22, 0, false⟩, ⟨26, 23, false⟩, ⟨23, 25, true⟩, ⟨25, 9, false⟩, ⟨9, 10, true⟩, ⟨10, 0, false⟩, ⟨0, 5, true⟩, ⟨5, 4, false⟩, ⟨4, 28, true⟩, ⟨27, 28, true⟩]⟩) (b := ⟨[20, 24, 34, 65, 66, 68, 129, 528, 1152, 2064, 2304], [⟨3, 8, true⟩, ⟨8, 4, false⟩, ⟨9, 11, true⟩, ⟨11, 1, false⟩, ⟨1, 16, true⟩, ⟨16, 14, false⟩, ⟨21, 32, true⟩, ⟨23, 24, true⟩, ⟨24, 4, false⟩, ⟨27, 29, true⟩, ⟨29, 18, false⟩, ⟨18, 19, true⟩, ⟨19, 0, false⟩, ⟨0, 15, true⟩, ⟨15, 14, false⟩, ⟨14, 17, true⟩, ⟨17, 2, false⟩, ⟨2, 7, true⟩, ⟨7, 4, false⟩, ⟨4, 31, true⟩, ⟨31, 30, false⟩, ⟨30, 32, true⟩]⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem transition : ConnectedWeakTwoNonDiagonalProfileAt 13 5 2 3 1 := by
  have e1 := addBeatProfile order1 order0 10 (by decide +kernel) (by decide +kernel) seedProfile
  have e2 := addBeatProfile order2 order1 11 (by decide +kernel) (by decide +kernel) e1
  have e3 := addBeatProfile order3 order2 12 (by decide +kernel) (by decide +kernel) e2
  have after := depthOne_of_cover targetOrder (by decide) (by decide) (by decide +kernel)
    targetOrdinary targetCover
  exact packMarked order3 targetOrder 0 (by decide) (0 : Fin 12)
    (paths_of_three_steps targetOrder 0 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) e3 after

#print axioms transition

end Depth1
end FiniteTopology.MarkedOrder.R865EndpointSpectrum.LegacyLowTargets
