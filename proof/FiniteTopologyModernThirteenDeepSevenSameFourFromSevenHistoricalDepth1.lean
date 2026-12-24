module

public import FiniteTopologyModernSevenHigherProfiles
public import FiniteTopologyModernSecondCoverSuborderCheck
public import FiniteTopologyModernSevenHeightOneProfiles
public import FiniteTopologyLSFirstSubdivisionBeatCover
public import FiniteTopologyLSRowConnectivityReflection
public import FiniteTopologyDeepEightRelabelIntermediate
public import FiniteTopologyModernThirteenDeepSevenSameFiveTwoPilotTransferSupport
public import ThirteenShallowEightSevenDenseNegative

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFour.ArchivalPositives.FourFromSevenHistoricalDepth1

open Topology WeakDeletionMaskedBeat TwelveDeepSevenEndpoints DeepEightCatalogue
open WeakTwoBlockDrop WeakTwoTenDepthDrop WeakTwoDeepStarDrops ThirteenDeepSevenSame

set_option maxHeartbeats 0
set_option maxRecDepth 95000
set_option linter.style.haveILetI false

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) :
    Fintype (CategoryOrder ord) := inferInstanceAs (Fintype (Fin n))
local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) :
    DecidableEq (CategoryOrder ord) := inferInstanceAs (DecidableEq (Fin n))
local instance {n : Nat} {r : Rows} (ord : StrictOrder (n + 1) r) (mark : Fin (n + 1)) :
    Fintype {p : CategoryOrder ord // p ≠ mark} :=
  inferInstanceAs (Fintype {p : Fin (n + 1) // p ≠ mark})


def rows0 : Rows := [2032, 2032, 240, 304, 0, 0, 0, 0, 0, 0, 0]
def rows1 : Rows := [4080, 2032, 240, 304, 0, 0, 0, 0, 0, 0, 0, 240]
def rows : Rows := [8176, 2032, 240, 304, 0, 0, 0, 0, 0, 0, 0, 240, 1808]
def targetRows : Rows := [1016, 120, 152, 0, 0, 0, 0, 0, 0, 0, 120, 904]
theorem seedOrder : StrictOrder 11 rows0 := orderCheck_sound (by decide +kernel)
theorem stepOrder : StrictOrder 12 rows1 := orderCheck_sound (by decide +kernel)
theorem order : StrictOrder 13 rows := orderCheck_sound (by decide +kernel)
theorem targetOrder : StrictOrder 12 targetRows := orderCheck_sound (by decide +kernel)
def mark : Fin 13 := 0


private def seedTips : Fin 7 → Fin 11 := ![4, 5, 6, 7, 8, 9, 10]
private def seedCycles : Fin 7 → Fin 7 → PairCycle 11 := ![  ![⟨0,0,[]⟩, ⟨0,1,[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]]
private def seedCharts : List CategoricalPiece := [⟨[0, 1, 2, 3, 4], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 4, 4, 3, 4, 5, 6, 7, 8, 9, 10], [4, 4, 4, 4, 4, 5, 6, 7, 8, 9, 10]]⟩, ⟨[0, 1, 2, 3, 5], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10], [5, 5, 5, 5, 4, 5, 6, 7, 8, 9, 10]]⟩, ⟨[0, 1, 2, 6], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 6, 6, 3, 4, 5, 6, 7, 8, 9, 10]]⟩, ⟨[0, 1, 2, 7], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 7, 7, 3, 4, 5, 6, 7, 8, 9, 10]]⟩, ⟨[0, 1, 3, 8], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [8, 8, 2, 3, 4, 5, 6, 7, 8, 9, 10], [8, 8, 2, 8, 4, 5, 6, 7, 8, 9, 10]]⟩, ⟨[0, 1, 9], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [9, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10]]⟩, ⟨[0, 1, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10]]⟩]

private theorem seedOrdinary :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder seedOrder)) 7 :=
  ordinary_of_pairCycles seedOrder seedTips seedCycles (by decide +kernel)
    (checkCategoricalPieces_sound seedOrder (pieces := seedCharts) (by decide +kernel))

private def seedLeft : CategoricalPiece := ⟨[0, 1, 2, 3], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 4, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 4, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 10]]⟩
private def seedRight : CategoricalPiece := ⟨[4, 5, 6, 7, 8, 9, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10], [0, 1, 2, 3, 0, 0, 6, 7, 8, 9, 10], [0, 1, 2, 3, 0, 0, 0, 7, 8, 9, 10], [0, 1, 2, 3, 0, 0, 0, 0, 8, 9, 10], [0, 1, 2, 3, 0, 0, 0, 0, 0, 9, 10], [0, 1, 2, 3, 0, 0, 0, 0, 0, 0, 10], [0, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0]]⟩

private theorem seedDepth :
    OrderCategoryDepthAt (CategoryOrder seedOrder) 2 2 7 2 :=
  profile_from_covers seedOrder (by decide) (by decide) (by decide) seedOrdinary
    (secondCover_of_checked_suborders seedOrder 0 seedLeft seedRight
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (fun _ => ThirteenShallowEightSeven.no_first_cover_of_strict_edge_count seedOrder
      (by decide) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)


private def targetTips : Fin 4 → Fin 12 := ![3, 4, 5, 6]
private def targetCycles : Fin 4 → Fin 4 → PairCycle 12 := ![  ![⟨0,0,[]⟩, ⟨0,10,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0]⟩, ⟨0,10,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0]⟩, ⟨0,10,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0]⟩],
  ![⟨0,10,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0]⟩, ⟨0,0,[]⟩, ⟨0,10,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0]⟩, ⟨0,10,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0]⟩],
  ![⟨0,10,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0]⟩, ⟨0,10,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0]⟩, ⟨0,0,[]⟩, ⟨0,10,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0]⟩],
  ![⟨0,10,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0]⟩, ⟨0,10,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0]⟩, ⟨0,10,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0]⟩, ⟨0,0,[]⟩]]
private def targetCharts : List CategoricalPiece := [⟨[0, 1, 2, 3, 10, 11], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 3, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 11, 11]]⟩, ⟨[0, 1, 2, 4, 8, 10, 11], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 4, 3, 4, 5, 6, 7, 8, 9, 4, 11], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 0, 11], [8, 8, 8, 3, 8, 5, 6, 7, 8, 9, 8, 11], [11, 11, 11, 3, 11, 5, 6, 7, 11, 9, 11, 11]]⟩, ⟨[0, 1, 2, 5, 7, 10, 11], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 7, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 7, 3, 4, 5, 6, 7, 8, 9, 5, 11], [0, 0, 7, 3, 4, 0, 6, 7, 8, 9, 0, 11], [7, 7, 7, 3, 4, 7, 6, 7, 8, 9, 7, 11], [11, 11, 11, 3, 4, 11, 6, 11, 8, 9, 11, 11]]⟩, ⟨[0, 1, 6, 9, 10, 11], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 6, 11], [0, 0, 2, 3, 4, 5, 0, 7, 8, 9, 0, 11], [9, 9, 2, 3, 4, 5, 9, 7, 8, 9, 9, 11], [11, 11, 2, 3, 4, 5, 11, 7, 8, 11, 11, 11]]⟩]

private theorem targetOrdinary :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder targetOrder)) 4 :=
  ordinary_of_pairCycles targetOrder targetTips targetCycles (by decide +kernel)
    (checkCategoricalPieces_sound targetOrder (pieces := targetCharts) (by decide +kernel))

private theorem targetCover :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder targetOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound targetOrder
    (faces := [1, 2, 4, 8, 9, 10, 12, 16, 17, 18, 20, 32, 33, 34, 64, 65, 66, 128, 129, 132, 256, 257, 512, 513, 1024, 1032, 1040, 1056, 1088, 2048, 2056, 2176, 2304, 2560]) (sd := [10785040, 74272, 525376, 1107296368, 0, 0, 0, 67110656, 0, 0, 0, 134230016, 0, 0, 268533760, 0, 0, 2148270080, 0, 0, 4297064448, 0, 8598323200, 0, 503316480, 0, 0, 0, 0, 16106127360, 0, 0, 0, 0])
    (a := ⟨[9, 12, 34, 66, 132, 257, 1032, 1040, 1088, 2176, 2560], [⟨7, 26, true⟩, ⟨11, 13, true⟩, ⟨13, 1, false⟩, ⟨1, 16, true⟩, ⟨16, 14, false⟩, ⟨14, 28, true⟩, ⟨20, 21, true⟩, ⟨21, 0, false⟩, ⟨0, 4, true⟩, ⟨4, 3, false⟩, ⟨22, 33, true⟩, ⟨26, 24, false⟩, ⟨28, 24, false⟩, ⟨24, 25, true⟩, ⟨25, 3, false⟩, ⟨3, 6, true⟩, ⟨6, 2, false⟩, ⟨2, 19, true⟩, ⟨19, 17, false⟩, ⟨17, 31, true⟩, ⟨31, 29, false⟩, ⟨29, 33, true⟩]⟩) (b := ⟨[10, 17, 18, 20, 33, 65, 129, 513, 1056, 2056, 2304], [⟨2, 10, true⟩, ⟨10, 7, false⟩, ⟨14, 15, true⟩, ⟨15, 0, false⟩, ⟨17, 18, true⟩, ⟨18, 0, false⟩, ⟨20, 32, true⟩, ⟨22, 23, true⟩, ⟨23, 0, false⟩, ⟨24, 27, true⟩, ⟨27, 11, false⟩, ⟨11, 12, true⟩, ⟨12, 0, false⟩, ⟨0, 8, true⟩, ⟨8, 7, false⟩, ⟨7, 9, true⟩, ⟨9, 1, false⟩, ⟨1, 5, true⟩, ⟨5, 3, false⟩, ⟨3, 30, true⟩, ⟨30, 29, false⟩, ⟨29, 32, true⟩]⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem targetDepth :
    OrderCategoryDepthAt (CategoryOrder targetOrder) 2 2 4 1 :=
  depthOne_of_cover targetOrder (by decide) (by decide) (by decide +kernel) targetOrdinary targetCover


theorem realized : HasAtlasProfile (ofRows order mark) 7 2 4 1 := by
  letI : Fintype (ofRows order mark).Point := inferInstanceAs (Fintype (Fin 13))
  letI : DecidableEq (ofRows order mark).Point := inferInstanceAs (DecidableEq (Fin 13))
  have step := addBeatProfile stepOrder seedOrder 11 (by decide +kernel) (by decide +kernel) seedDepth
  have before := addBeatProfile order stepOrder 12 (by decide +kernel) (by decide +kernel) step
  have weak : IsWeakPoint (show CategoryOrder order from mark) :=
    (weakWithin_iff_isWeakPoint order mark).mp
      ((greedyWeakCheck_iff order List.nodup_range (fun _ hx => List.mem_range.mp hx) mark.val).mp
        (by decide +kernel))
  let deletion := deleteMarkOrderIso order targetOrder mark (by decide +kernel)
  have after := targetDepth.of_orderIso deletion.symm
  have linked := orderComponentCount_one_of_rowConnectivityCheck order (by decide +kernel)
  exact ⟨by decide,inferInstance,linked,⟨inferInstance,inferInstance,weak,before,after⟩⟩

#print axioms realized


end FiniteTopology.MarkedOrder.TwelveDeepSevenFour.ArchivalPositives.FourFromSevenHistoricalDepth1
