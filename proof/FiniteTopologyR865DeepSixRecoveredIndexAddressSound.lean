module

public import FiniteTopologyR865DeepSixOriginalIndexedThreshold

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RecoveredRawIndex

open Topology R490FloorChecks
open R490FloorChecks.Light (RowBank rowsAtChunkAddresses)

theorem targetBank_flatten_append {q : Nat} {left right : List (List Rows)}
    (leftFloor : TargetFloorBank q left.flatten)
    (rightFloor : TargetFloorBank q right.flatten) :
    TargetFloorBank q (left ++ right).flatten := by
  rw [List.flatten_append]
  exact targetBank_append leftFloor rightFloor

theorem targetBank_of_address_window {q : Nat} {parts buckets : List (List Rows)}
    (partFloor : TargetFloorBank q parts.flatten)
    (addresses : List (List (Nat × Nat)))
    (located : rowsAtChunkAddresses parts addresses = buckets.map (fun rows => rows.map some)) :
    TargetFloorBank q buckets.flatten := by
  intro n b row order size found cover
  obtain ⟨keys, actual, contained⟩ := List.mem_flatten.mp found
  have locatedKeys : keys.map some ∈ rowsAtChunkAddresses parts addresses := by
    rw [located]
    exact List.mem_map.mpr ⟨keys, actual, rfl⟩
  change keys.map some ∈ addresses.map
    (fun bucket => bucket.map fun i => (parts[i.1]?.getD [])[i.2]?) at locatedKeys
  obtain ⟨bucket, _, bucketEq⟩ := List.mem_map.mp locatedKeys
  have entry : some row ∈ bucket.map (fun i => (parts[i.1]?.getD [])[i.2]?) := by
    rw [bucketEq]
    exact List.mem_map.mpr ⟨row, contained, rfl⟩
  obtain ⟨i, _, rowEq⟩ := List.mem_map.mp entry
  cases part : parts[i.1]? with
  | none => simp [part] at rowEq
  | some chunk =>
    simp only [part, Option.getD_some] at rowEq
    exact partFloor order size
      (List.mem_flatten.mpr ⟨chunk, List.mem_of_getElem? part, List.mem_of_getElem? rowEq⟩) cover

theorem lookup_sound_of_bucket_floors {q : Nat} {bank : RowBank}
    (floors : TargetFloorBank q bank.buckets.toList.flatten) : TargetLookupSound q bank.contains := by
  intro n b row order size found cover
  unfold RowBank.contains at found
  cases stored : bank.buckets[RowBank.address bank.buckets.size row]? with
  | none => simp only [stored, Option.getD_none, List.contains_nil, Bool.false_eq_true] at found
  | some keys =>
    have actual : keys ∈ bank.buckets.toList :=
      Array.mem_toList_iff.mpr (Array.mem_iff_getElem?.mpr ⟨_, stored⟩)
    have contained : row ∈ keys :=
      List.contains_iff_mem.mp (by simpa only [stored, Option.getD_some] using found)
    exact floors order size (List.mem_flatten.mpr ⟨keys, actual, contained⟩) cover

#print axioms targetBank_of_address_window
#print axioms lookup_sound_of_bucket_floors

end FiniteTopology.R865DeepSixThreshold.RecoveredRawIndex
