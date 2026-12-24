module

public import ThirteenOneBeatScreenShard00
public import ThirteenOneBeatScreenShard01
public import ThirteenOneBeatScreenShard02
public import ThirteenOneBeatScreenShard03
public import ThirteenOneBeatScreenShard04
public import ThirteenOneBeatScreenShard05
public import ThirteenOneBeatScreenShard06
public import ThirteenOneBeatScreenShard07
public import ThirteenOneBeatScreenShard08
public import ThirteenOneBeatScreenShard09
public import ThirteenOneBeatScreenShard10
public import ThirteenOneBeatScreenShard11
public import ThirteenOneBeatScreenShard12
public import ThirteenOneBeatScreenShard13
public import ThirteenOneBeatScreenShard14
public import ThirteenOneBeatScreenShard15
public import ThirteenOneBeatScreenShard16
public import ThirteenOneBeatScreenShard17
public import ThirteenNoBeatWeakShardSound
public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore.Screen

open FiniteTopology Topology ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem layouts_count : (Normalized.validLayouts 8).length = 1659 := by decide +kernel

def printed (block : Fin 18) : List CoreScreen :=
  (![S00.written, S01.written, S02.written, S03.written, S04.written, S05.written, S06.written, S07.written, S08.written, S09.written, S10.written, S11.written, S12.written, S13.written, S14.written, S15.written, S16.written, S17.written]) block

theorem linked (block : Fin 18) :
    (printed block).map CoreScreen.core =
      ((Normalized.validLayouts 8).drop (96*block.val)).take (min 96 (1659 - 96*block.val)) := by
  fin_cases block
  · exact S00.rows_agree
  · exact S01.rows_agree
  · exact S02.rows_agree
  · exact S03.rows_agree
  · exact S04.rows_agree
  · exact S05.rows_agree
  · exact S06.rows_agree
  · exact S07.rows_agree
  · exact S08.rows_agree
  · exact S09.rows_agree
  · exact S10.rows_agree
  · exact S11.rows_agree
  · exact S12.rows_agree
  · exact S13.rows_agree
  · exact S14.rows_agree
  · exact S15.rows_agree
  · exact S16.rows_agree
  · exact S17.rows_agree

theorem scanned (block : Fin 18) : (printed block).all CoreScreen.verifies = true := by
  fin_cases block
  · exact S00.verified
  · exact S01.verified
  · exact S02.verified
  · exact S03.verified
  · exact S04.verified
  · exact S05.verified
  · exact S06.verified
  · exact S07.verified
  · exact S08.verified
  · exact S09.verified
  · exact S10.verified
  · exact S11.verified
  · exact S12.verified
  · exact S13.verified
  · exact S14.verified
  · exact S15.verified
  · exact S16.verified
  · exact S17.verified

def retainedRows : List Rows := (List.finRange 18).flatMap fun k => keptRows (printed k)

theorem retained_count : retainedRows.length = 178 := by decide +kernel

theorem actual_normalized_core_is_retained {r : Rows} (present : r ∈ Normalized.validLayouts 8)
    (ord : StrictOrder 12 r) (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) 8)
    (core : NoBeat (CategoryOrder ord)) (eight : (maxima (CategoryOrder ord)).card = 8) :
    r ∈ retainedRows := by
  obtain ⟨i,hit⟩ := mem_take_drop96 present
  have n : (((Normalized.validLayouts 8).length + 95) / 96) = 18 := by simp [layouts_count]
  let k := Fin.cast n i
  have placed : r ∈ (printed k).map CoreScreen.core := by
    rw [linked k]
    simpa only [k, Fin.val_cast, layouts_count] using hit
  exact List.mem_flatMap.mpr ⟨k,List.mem_finRange _,
    actual_core_in_keptRows (scanned k) placed ord ordinary core eight⟩

#print axioms retained_count
#print axioms actual_normalized_core_is_retained

end ThirteenNoBeatLayout.OneBeatCore.Screen
