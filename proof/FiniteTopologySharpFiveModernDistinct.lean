module

public import FiniteTopologySharpFiveModernArchiveSound
public import FiniteTopologyUnmarkedDegreeFingerprint

@[expose] public section

namespace FiniteTopology.SharpFiveModern

open MarkedOrder.ThirteenShallowEightRegrowthModern

def sourceWitnessIndices : List Nat := [0, 2, 4, 5, 7, 8, 9, 10, 11, 12, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 57, 58, 59, 60, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 110, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 130, 132, 134, 136, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 160, 162, 164, 166, 167, 168, 169, 170, 171, 172, 173, 174, 176, 178, 180, 182, 183, 185, 187, 188, 189, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 229, 230, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245]
def targetWitnessIndices : List Nat := [0, 5, 8, 12, 14, 17, 20, 23, 27, 32, 36, 40, 44, 49, 53, 57, 61, 65, 69, 73, 77, 81, 85, 90, 94, 98, 102, 106, 110, 114, 118, 122, 126, 130, 134, 138, 142, 146, 150, 154, 158, 162, 166, 170, 174, 178, 182, 187, 189, 191, 193, 194, 198, 201, 205, 208, 211, 214, 218, 221, 224, 227, 230, 233, 236, 239, 242]

def rowsAtArchiveIndices (indices : List Nat) (project : Entry → Rows) : List Rows :=
  let entries := archive.toArray
  indices.filterMap fun j => entries[j]?.map project

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem source_witnesses_checked :
    rowsAtArchiveIndices sourceWitnessIndices Entry.source = sourceRepresentatives :=
  by decide +kernel

theorem target_witnesses_checked :
    rowsAtArchiveIndices targetWitnessIndices Entry.survivor = targetRepresentatives :=
  by decide +kernel

private theorem rowsAtArchiveIndices_realized {r : Rows} {indices : List Nat} {project : Entry → Rows}
    (listed : r ∈ rowsAtArchiveIndices indices project) : ∃ entry ∈ archive, project entry = r := by
  obtain ⟨i, _, matched⟩ := List.mem_filterMap.mp listed
  cases lookup : archive.toArray[i]? with
  | none => simp [lookup] at matched
  | some entry =>
    rw [List.getElem?_toArray] at lookup
    have he := List.mem_of_getElem? lookup
    exact ⟨entry, he, by simpa [List.getElem?_toArray, lookup] using matched⟩

theorem source_rep_in_archive {r : Rows} (listed : r ∈ sourceRepresentatives) :
    ∃ entry ∈ archive, entry.source = r :=
  rowsAtArchiveIndices_realized (source_witnesses_checked.symm ▸ listed)

theorem target_rep_in_archive {r : Rows} (listed : r ∈ targetRepresentatives) :
    ∃ entry ∈ archive, entry.survivor = r :=
  rowsAtArchiveIndices_realized (target_witnesses_checked.symm ▸ listed)

theorem unmarked_source_fingerprint_verified :
    sourceRepresentatives.map (unmarkedDegreeFingerprint 13) = unmarkedSourceKeys := by decide +kernel

theorem target_fingerprint_verified :
    targetRepresentatives.map (unmarkedDegreeFingerprint 12) = targetKeys := by decide +kernel

private theorem distinct_fingerprints {n : Nat} {rows : List Rows}
    (distinct : (rows.map (unmarkedDegreeFingerprint n)).Nodup)
    {r s : Rows} (hl : r ∈ rows) (hr : s ∈ rows) (different : r ≠ s)
    (left : StrictOrder n r) (right : StrictOrder n s) :
    ¬ Nonempty (CategoryOrder left ≃o CategoryOrder right) := by
  rintro ⟨e⟩
  have injective := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ distinct)).mp distinct
  exact different (injective r hl s hr (unmarkedDegreeFingerprint_eq_of_iso left right e))

theorem pairwise_unmarked_source_classes {r s : Rows}
    (hl : r ∈ sourceRepresentatives) (hr : s ∈ sourceRepresentatives) (different : r ≠ s) :
    ¬ Nonempty (CategoryOrder (sourceOrder hl) ≃o CategoryOrder (sourceOrder hr)) := by
  apply distinct_fingerprints ?_ hl hr different (sourceOrder hl) (sourceOrder hr)
  rw [unmarked_source_fingerprint_verified]
  decide

theorem pairwise_target_classes {r s : Rows}
    (hl : r ∈ targetRepresentatives) (hr : s ∈ targetRepresentatives) (different : r ≠ s) :
    ¬ Nonempty (CategoryOrder (targetOrder hl) ≃o CategoryOrder (targetOrder hr)) := by
  apply distinct_fingerprints ?_ hl hr different (targetOrder hl) (targetOrder hr)
  rw [target_fingerprint_verified]
  decide

#print axioms source_rep_in_archive
#print axioms target_rep_in_archive
#print axioms pairwise_unmarked_source_classes
#print axioms pairwise_target_classes

end FiniteTopology.SharpFiveModern
