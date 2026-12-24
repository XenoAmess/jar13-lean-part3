module

public import FiniteTopologyR865DeepSixOriginalIndexedThreshold

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold

open Topology ObstructionStructure WeakDeletionLevelLayouts WeakDeletionMaskedBeat WeakTwoBlockDrop
open R490FloorChecks
open R490FloorChecks.Light (RowBank rowsAtChunkAddresses)

set_option maxRecDepth 25000
set_option maxHeartbeats 0

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

def originalMarkIndexedTest (n q : Nat) (targets : Rows → Bool) (rows : Rows)
    (mark : Fin (n+1)) : Bool :=
  let up := upperMasks (n+1) rows
  let down := lowerMasks (n+1) rows
  let active := fullMask (n+1)
  if maximaAboveCount (n+1) rows mark < 7-q || maskedBeat up down active mark || !maskedWeak up down mark then true
  else branchFloorCheck n q (vertexDeletionRows rows mark) ||
    (let live := fastCoreAfterDeletion up down mark
     let compressed := compressedRows rows live
     branchFloorCheck live.length q compressed || targets compressed)

theorem floor_of_original_mark_indexed_test {n q b : Nat} {r : Rows} {targets : Rows → Bool}
    (ord : StrictOrder (n+1) r) (bank : TargetLookupSound q targets)
    (x : CategoryOrder ord) (checked : originalMarkIndexedTest n q targets r x = true) (point : IsWeakPoint x)
    (before : HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) 6)
    (notBeat : ¬ (UpBeat x ∨ DownBeat x))
    (cover : HasCategoricalOpenCover (WithLowerSet {y : CategoryOrder ord // y ≠ x}) b) : q ≤ b := by
  let label : Fin (n+1) := x
  by_cases small : maximaAboveCount (n+1) r label < 7-q
  · have measure : maximaAboveCount (n+1) r label = (maximaAbove x).card :=
      maximaAboveCount_eq ord x
    have bound : 6 ≤ b + (maximaAbove x).card :=
      ordinary_le_add_maximaAbove_of_deletion x before cover
    rw [measure] at small
    omega
  have mark : originalMarkIndexedTest n q targets r label = true := checked
  have yes : maskedWeak (upperMasks (n+1) r) (lowerMasks (n+1) r) label = true :=
    (maskedWeak_iff ord label).mpr
      ((greedyWeakCheck_iff ord List.nodup_range (fun _ => List.mem_range.mp) x.val).mpr
        ((weakWithin_iff_isWeakPoint ord label).mpr point))
  have no : maskedBeat (upperMasks (n+1) r) (lowerMasks (n+1) r) (fullMask (n+1)) label = false := by
    rw [maskedBeat_eq,activePoints_fullMask]
    exact Bool.eq_false_iff.mpr (fun beat => notBeat ((beatWithin_full_iff ord x).mp beat))
  simp only [originalMarkIndexedTest, small,decide_false,yes,no,Bool.not_true,Bool.false_or,Bool.false_eq_true,if_false,
    Bool.or_eq_true] at mark
  rcases mark with direct | core | known
  · let target := vertexDeletionRows_strictOrder ord label
    let iso : CategoryOrder target ≃o {y : CategoryOrder ord // y ≠ x} :=
      deleteMarkOrderIso ord target label (by
        intro i j
        simp only [labelLE, vertexDeletionRows_strict, Fin.succAbove_right_injective.eq_iff])
    exact branchFloorCheck_sound target direct (cover.of_homeomorph (lowerSetHomeomorph iso))
  · rw [fastCoreAfterDeletion_eq] at core
    let live := rowCoreAfterDeletion (n+1) r x.val
    let model := compressedOrder ord (live := live) (fun _ h => rowCoreAfterDeletion_bounded h)
    exact branchFloorCheck_sound model core (cover_of_compressed_survivor ord x cover)
  · rw [fastCoreAfterDeletion_eq] at known
    let live := rowCoreAfterDeletion (n+1) r x.val
    let model := compressedOrder ord (live := live) (fun _ h => rowCoreAfterDeletion_bounded h)
    exact bank model (by simp [compressedRows]) known (cover_of_compressed_survivor ord x cover)

#print axioms floor_of_original_mark_indexed_test

end FiniteTopology.R865DeepSixThreshold
