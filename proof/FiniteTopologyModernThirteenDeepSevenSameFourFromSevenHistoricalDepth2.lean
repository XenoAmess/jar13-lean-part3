module

public import FiniteTopologyModernSevenHigherProfiles
public import FiniteTopologyModernSecondCoverSuborderCheck
public import FiniteTopologyModernSevenHeightOneProfiles
public import FiniteTopologyLSFirstSubdivisionBeatCover
public import FiniteTopologyLSRowConnectivityReflection
public import FiniteTopologyDeepEightRelabelIntermediate
public import FiniteTopologyModernThirteenDeepSevenSameFiveTwoPilotTransferSupport
public import ThirteenShallowEightSevenDenseNegative
public import FiniteTopologyModernThirteenDeepSevenSameFiveTwoLargerSource023

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFour.ArchivalPositives.FourFromSevenHistoricalDepth2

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


def rows0 : Rows := [2032, 2032, 240, 240, 0, 0, 0, 0, 0, 0, 0]
def rows1 : Rows := [4080, 2032, 240, 240, 0, 0, 0, 0, 0, 0, 0, 240]
def rows : Rows := [8176, 2032, 240, 240, 0, 0, 0, 0, 0, 0, 0, 240, 1808]
def targetRows : Rows := [1016, 120, 120, 0, 0, 0, 0, 0, 0, 0, 120, 904]
theorem seedOrder : StrictOrder 11 rows0 := orderCheck_sound (by decide +kernel)
theorem stepOrder : StrictOrder 12 rows1 := orderCheck_sound (by decide +kernel)
theorem order : StrictOrder 13 rows := orderCheck_sound (by decide +kernel)
theorem targetOrder : StrictOrder 12 targetRows := orderCheck_sound (by decide +kernel)
def mark : Fin 13 := 0


private theorem seedDepth :
    OrderCategoryDepthAt (CategoryOrder seedOrder) 2 2 7 2 := by
  let mapping : MarkedRelabel 11 := ⟨#v[0,1,2,3,7,8,9,10,4,5,6]⟩
  obtain ⟨_, rename, _⟩ := MarkedRelabel.correct_sound
    (show mapping.correct rows0 ThirteenDeepSevenFiveTwo.FiveTwoLargerSource023.Proof.rows 0 0
      by decide +kernel) seedOrder
  exact ThirteenDeepSevenFiveTwo.profile_along_row_iso seedOrder
    ThirteenDeepSevenFiveTwo.FiveTwoLargerSource023.order rename
    ThirteenDeepSevenFiveTwo.FiveTwoLargerSource023.holds


private def targetTips : Fin 4 → Fin 12 := ![3, 4, 5, 6]
private def targetCycles : Fin 4 → Fin 4 → PairCycle 12 := ![  ![⟨0,0,[]⟩, ⟨0,10,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0]⟩, ⟨0,10,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0]⟩, ⟨0,10,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0]⟩],
  ![⟨0,10,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0]⟩, ⟨0,0,[]⟩, ⟨0,10,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0]⟩, ⟨0,10,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0]⟩],
  ![⟨0,10,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0]⟩, ⟨0,10,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0]⟩, ⟨0,0,[]⟩, ⟨0,10,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0]⟩],
  ![⟨0,10,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0]⟩, ⟨0,10,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0]⟩, ⟨0,10,[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0]⟩, ⟨0,0,[]⟩]]
private def targetCharts : List CategoricalPiece := [⟨[0, 1, 2, 3, 10, 11], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 3, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 11, 11]]⟩, ⟨[0, 1, 2, 4, 7, 10, 11], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 4, 3, 4, 5, 6, 7, 8, 9, 4, 11], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 0, 11], [7, 7, 7, 3, 7, 5, 6, 7, 8, 9, 7, 11], [11, 11, 11, 3, 11, 5, 6, 11, 8, 9, 11, 11]]⟩, ⟨[0, 1, 2, 5, 8, 10, 11], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 5, 3, 4, 5, 6, 7, 8, 9, 5, 11], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 0, 11], [8, 8, 8, 3, 4, 8, 6, 7, 8, 9, 8, 11], [11, 11, 11, 3, 4, 11, 6, 7, 11, 9, 11, 11]]⟩, ⟨[0, 1, 2, 6, 9, 10, 11], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 6, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 6, 3, 4, 5, 6, 7, 8, 9, 6, 11], [0, 0, 0, 3, 4, 5, 0, 7, 8, 9, 0, 11], [9, 9, 9, 3, 4, 5, 9, 7, 8, 9, 9, 11], [11, 11, 11, 3, 4, 5, 11, 7, 8, 11, 11, 11]]⟩]

private theorem targetOrdinary :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder targetOrder)) 4 :=
  ordinary_of_pairCycles targetOrder targetTips targetCycles (by decide +kernel)
    (checkCategoricalPieces_sound targetOrder (pieces := targetCharts) (by decide +kernel))


private def targetLeft : CategoricalPiece := ⟨[0, 1, 2, 10, 11], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 5, 6, 7, 8, 9, 3, 11], [0, 0, 0, 3, 4, 5, 6, 7, 8, 9, 0, 11], [0, 0, 0, 3, 4, 5, 6, 7, 8, 9, 0, 3], [0, 0, 0, 3, 4, 5, 6, 7, 8, 9, 0, 0]]⟩
private def targetRight : CategoricalPiece := ⟨[3, 4, 5, 6, 7, 8, 9], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 0, 0, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 0, 0, 0, 6, 7, 8, 9, 10, 11], [0, 1, 2, 0, 0, 0, 0, 7, 8, 9, 10, 11], [0, 1, 2, 0, 0, 0, 0, 0, 8, 9, 10, 11], [0, 1, 2, 0, 0, 0, 0, 0, 0, 9, 10, 11], [0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 10, 11]]⟩

private theorem targetDepth :
    OrderCategoryDepthAt (CategoryOrder targetOrder) 2 2 4 2 :=
  profile_from_covers targetOrder (by decide) (by decide) (by decide) targetOrdinary
    (secondCover_of_checked_suborders targetOrder 0 targetLeft targetRight
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (fun _ => ThirteenShallowEightSeven.no_first_cover_of_strict_edge_count targetOrder
      (by decide) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)


theorem realized : HasAtlasProfile (ofRows order mark) 7 2 4 2 := by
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


end FiniteTopology.MarkedOrder.TwelveDeepSevenFour.ArchivalPositives.FourFromSevenHistoricalDepth2
