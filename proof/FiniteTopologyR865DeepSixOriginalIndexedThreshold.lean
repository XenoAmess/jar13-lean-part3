module

public import FiniteTopologyR865DeepSixOriginalThresholdGeometry
public import FiniteTopologyR490NoBeatIndexedBankChunkAddresses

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

def TargetLookupSound (q : Nat) (lookup : Rows → Bool) : Prop :=
  ∀ {n b : Nat} {r : Rows} (ord : StrictOrder n r),
    r.length = n → lookup r = true →
    HasCategoricalOpenCover (WithLowerSet (CategoryOrder ord)) b → q ≤ b

/-- Only reported members need a geometric proof. This permits small lookup
tables for individual exact screens and avoids a second exhaustive table test. -/
theorem target_lookup_sound_of_chunk_addresses {q : Nat} {bank : RowBank}
    {table : List (List Rows)} (certified : TargetFloorBank q table.flatten)
    (addresses : List (List (Nat × Nat)))
    (located : rowsAtChunkAddresses table addresses =
      bank.buckets.toList.map (fun rows => rows.map some)) :
    TargetLookupSound q bank.contains := by
  intro n b row order size found cover
  unfold RowBank.contains at found
  cases stored : bank.buckets[RowBank.address bank.buckets.size row]? with
  | none => simp only [stored, Option.getD_none, List.contains_nil, Bool.false_eq_true] at found
  | some keys =>
    have actual : keys ∈ bank.buckets.toList :=
      Array.mem_toList_iff.mpr (Array.mem_iff_getElem?.mpr ⟨_, stored⟩)
    have contained : row ∈ keys :=
      List.contains_iff_mem.mp (by simpa only [stored, Option.getD_some] using found)
    have locatedKeys : keys.map some ∈ rowsAtChunkAddresses table addresses := by
      rw [located]
      exact List.mem_map.mpr ⟨keys, actual, rfl⟩
    change keys.map some ∈ addresses.map
      (fun bucket => bucket.map fun i => (table[i.1]?.getD [])[i.2]?) at locatedKeys
    obtain ⟨bucket, _, bucketEq⟩ := List.mem_map.mp locatedKeys
    have entry : some row ∈ bucket.map (fun i => (table[i.1]?.getD [])[i.2]?) := by
      rw [bucketEq]
      exact List.mem_map.mpr ⟨row, contained, rfl⟩
    obtain ⟨i, _, rowEq⟩ := List.mem_map.mp entry
    cases part : table[i.1]? with
    | none => simp [part] at rowEq
    | some chunk =>
      simp only [part, Option.getD_some] at rowEq
      exact certified order size
        (List.mem_flatten.mpr ⟨chunk, List.mem_of_getElem? part, List.mem_of_getElem? rowEq⟩) cover

def markedIndexedFloorCheck (n q : Nat) (targets : Rows → Bool) (rows : Rows) : Bool :=
  let up := upperMasks (n+1) rows
  let down := lowerMasks (n+1) rows
  let active := fullMask (n+1)
  (List.finRange (n+1)).all fun mark =>
    if maximaAboveCount (n+1) rows mark < 7 - q || maskedBeat up down active mark || !maskedWeak up down mark then true
    else branchFloorCheck n q (vertexDeletionRows rows mark) ||
      (let live := fastCoreAfterDeletion up down mark
       let compressed := compressedRows rows live
       branchFloorCheck live.length q compressed || targets compressed)

def noBeatIndexedFloorCheck (n m k a q : Nat) (sources : List Rows) (targets : Rows → Bool) (r : Rows) : Bool :=
  coreRejected (n+1) m k a r || sources.contains r || markedIndexedFloorCheck n q targets r

def markedIndexedFloorCheckFast (n q : Nat) (targets : Rows → Bool) (rows : Rows) : Bool :=
  let up := upperMasks (n+1) rows
  let down := lowerMasks (n+1) rows
  let active := fullMask (n+1)
  let peaks := (List.finRange (n+1)).filter (noSuccessor rows)
  (List.finRange (n+1)).all fun mark =>
    let above := (peaks.filter (fun q => mark.val == q.val || strict rows mark.val q.val)).length
    if above < 7-q || maskedBeat up down active mark || !maskedWeak up down mark then true
    else branchFloorCheckFast n q (vertexDeletionRows rows mark) ||
      (let live := fastCoreAfterDeletion up down mark
       let compressed := compressedRows rows live
       branchFloorCheckFast live.length q compressed || targets compressed)

theorem markedIndexedFloorCheckFast_eq (n q : Nat) (targets : Rows → Bool) (r : Rows) :
    markedIndexedFloorCheckFast n q targets r = markedIndexedFloorCheck n q targets r := by
  simp only [markedIndexedFloorCheckFast, markedIndexedFloorCheck, branchFloorCheckFast_eq,
    maximaAboveCount, List.filter_filter, Bool.and_comm]

def noBeatIndexedFloorCheckFast (n m k a q : Nat) (sources : List Rows) (targets : Rows → Bool) (r : Rows) : Bool :=
  (!minimaDegreeSorted (n+1) m r || maxCount (n+1) r != k) ||
  (let up := upperMasks (n+1) r
   let down := lowerMasks (n+1) r
   let full := fullMask (n+1)
   ((List.finRange (n+1)).any (maskedBeat up down full) || disconnectedRow (n+1) r)) ||
  (decide (k = a) && pairCheckFast (n+1) r) ||
  sources.contains r || markedIndexedFloorCheckFast n q targets r

theorem noBeatIndexedFloorCheckFast_eq (n m k a q : Nat) (sources : List Rows) (targets : Rows → Bool) (r : Rows) :
    noBeatIndexedFloorCheckFast n m k a q sources targets r =
      noBeatIndexedFloorCheck n m k a q sources targets r := by
  simp only [noBeatIndexedFloorCheckFast, noBeatIndexedFloorCheck, coreRejected,
    pairCheckFast_eq, markedIndexedFloorCheckFast_eq]

theorem floor_of_marked_indexed_check {n q b : Nat} {r : Rows} {targets : Rows → Bool}
    (ord : StrictOrder (n+1) r) (checked : markedIndexedFloorCheck n q targets r = true)
    (bank : TargetLookupSound q targets) (x : CategoryOrder ord) (point : IsWeakPoint x)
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
  have mark := List.all_eq_true.mp checked label (List.mem_finRange label)
  have yes : maskedWeak (upperMasks (n+1) r) (lowerMasks (n+1) r) label = true :=
    (maskedWeak_iff ord label).mpr
      ((greedyWeakCheck_iff ord List.nodup_range (fun _ => List.mem_range.mp) x.val).mpr
        ((weakWithin_iff_isWeakPoint ord label).mpr point))
  have no : maskedBeat (upperMasks (n+1) r) (lowerMasks (n+1) r) (fullMask (n+1)) label = false := by
    rw [maskedBeat_eq,activePoints_fullMask]
    exact Bool.eq_false_iff.mpr (fun beat => notBeat ((beatWithin_full_iff ord x).mp beat))
  simp only [small,decide_false,yes,no,Bool.not_true,Bool.false_or,Bool.false_eq_true,if_false,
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

#print axioms target_lookup_sound_of_chunk_addresses
#print axioms noBeatIndexedFloorCheckFast_eq
#print axioms floor_of_marked_indexed_check

end FiniteTopology.R865DeepSixThreshold
