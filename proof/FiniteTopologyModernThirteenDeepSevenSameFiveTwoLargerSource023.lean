module

public import FiniteTopologyModernSevenHigherProfiles
public import FiniteTopologyModernThirteenDeepSevenSameThreeBeatProfileSupport
public import ThirteenShallowEightSevenDenseNegative

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenFiveTwo.FiveTwoLargerSource023

open Topology ThirteenDeepSevenSame TwelveDeepSevenEndpoints TwelveDeepSevenSame
open DeepEightScreen WeakDeletionMaskedBeat

set_option linter.style.haveILetI false
set_option maxHeartbeats 0
set_option maxRecDepth 95000

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) :
    Fintype (CategoryOrder ord) := inferInstanceAs (Fintype (Fin n))
local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) :
    DecidableEq (CategoryOrder ord) := inferInstanceAs (DecidableEq (Fin n))

namespace Proof

def rows : Rows := [2032, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0]
def coreRows : Rows := [2032, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0]
private def tips : Fin 7 → Fin 11 := #v[4, 5, 6, 7, 8, 9, 10].get
private def cycles : Fin 7 → Fin 7 → PairCycle 11 := ![  ![⟨0,0,[]⟩, ⟨0,1,[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]]
private def ordinaryCharts : List CategoricalPiece := [⟨[0, 1, 4], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 2, 3, 0, 5, 6, 7, 8, 9, 10]]⟩, ⟨[0, 1, 5], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 2, 3, 4, 0, 6, 7, 8, 9, 10]]⟩, ⟨[0, 1, 6], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 2, 3, 4, 5, 0, 7, 8, 9, 10]]⟩, ⟨[0, 1, 2, 3, 7], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 7, 7, 3, 4, 5, 6, 7, 8, 9, 10], [7, 7, 7, 7, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 0, 4, 5, 6, 0, 8, 9, 10]]⟩, ⟨[0, 1, 2, 3, 8], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [8, 8, 2, 3, 4, 5, 6, 7, 8, 9, 10], [8, 8, 8, 3, 4, 5, 6, 7, 8, 9, 10], [8, 8, 8, 8, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 0, 4, 5, 6, 7, 0, 9, 10]]⟩, ⟨[0, 1, 2, 3, 9], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [9, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10], [9, 9, 9, 3, 4, 5, 6, 7, 8, 9, 10], [9, 9, 9, 9, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 0, 4, 5, 6, 7, 8, 0, 10]]⟩, ⟨[0, 1, 2, 3, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 10, 10, 3, 4, 5, 6, 7, 8, 9, 10], [10, 10, 10, 10, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 0]]⟩]

private def chartLeft : CategoricalPiece := ⟨[0, 1, 2], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 7, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 3, 4, 5, 6, 7, 8, 9, 10]]⟩

private def chartRight : CategoricalPiece := ⟨[3, 4, 5, 6, 7, 8, 9, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 3, 8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 3, 3, 9, 10], [0, 1, 2, 3, 4, 5, 6, 3, 3, 3, 10], [0, 1, 2, 10, 4, 5, 6, 10, 10, 10, 10], [0, 1, 2, 10, 0, 5, 6, 10, 10, 10, 10], [0, 1, 2, 10, 0, 0, 6, 10, 10, 10, 10], [0, 1, 2, 10, 0, 0, 0, 10, 10, 10, 10], [0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0]]⟩

private theorem coreProfile (ord : StrictOrder 11 coreRows) :
    OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  profile_from_covers ord (by decide) (by decide) (by decide)
    (ordinary_of_pairCycles ord tips cycles (by decide +kernel)
      (checkCategoricalPieces_sound ord (pieces := ordinaryCharts) (by decide +kernel)))
    (secondCover_of_checked_suborders ord 0 chartLeft chartRight (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
    (fun _ => ThirteenShallowEightSeven.no_first_cover_of_strict_edge_count ord
      (by decide) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)


theorem profile (ord0 : StrictOrder 11 rows) :
    OrderCategoryDepthAt (CategoryOrder ord0) 2 2 7 2 := by
  have exactCore := coreProfile ord0
  exact exactCore

end Proof

theorem order : StrictOrder 11 Proof.rows := orderCheck_sound (by decide +kernel)

theorem holds : OrderCategoryDepthAt (CategoryOrder order) 2 2 7 2 :=
  Proof.profile order

#print axioms holds

end FiniteTopology.MarkedOrder.ThirteenDeepSevenFiveTwo.FiveTwoLargerSource023
