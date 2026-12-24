module

public import ThirteenNoBeatFilteredWeakSound
public meta import Mathlib.Tactic.FinCases
public import ThirteenNoBeatFilteredShard50
public import ThirteenNoBeatFilteredShard51
public import ThirteenNoBeatFilteredShard52
public import ThirteenNoBeatFilteredShard53
public import ThirteenNoBeatFilteredShard54
public import ThirteenNoBeatFilteredShard55
public import ThirteenNoBeatFilteredShard56

@[expose] public section

namespace ThirteenNoBeatLayout.A3B7

open FilteredShards

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem layouts_count : (tops 3 7).length = 1287 := by decide +kernel

def known (chunk : Fin 14) : List (List Nat × List (Fin 13)) :=
  (![a3b7i0000, a3b7i0096, a3b7i0192, a3b7i0288, a3b7i0384, a3b7i0480, a3b7i0576, a3b7i0672, a3b7i0768, a3b7i0864, a3b7i0960, a3b7i1056, a3b7i1152, a3b7i1248]) chunk

theorem known_eq (i : Fin 14) :
    checkedFilteredShard 3 7 (96*i.val) (min 96 (1287 - 96*i.val)) = known i := by
  fin_cases i
  · exact a3b7i0000_verified
  · exact a3b7i0096_verified
  · exact a3b7i0192_verified
  · exact a3b7i0288_verified
  · exact a3b7i0384_verified
  · exact a3b7i0480_verified
  · exact a3b7i0576_verified
  · exact a3b7i0672_verified
  · exact a3b7i0768_verified
  · exact a3b7i0864_verified
  · exact a3b7i0960_verified
  · exact a3b7i1056_verified
  · exact a3b7i1152_verified
  · exact a3b7i1248_verified

def observed : List (List Nat × List (Fin 13)) :=
  (List.finRange 14).flatMap known

theorem weak_mem_observed {top : List Nat} (hit : top ∈ tops 3 7)
    {mark : Fin 13} (weak : mark ∈ actualMarks (orderedRows 3 7 top))
    (retained : hasCategoricalMaximalPair 3 7 top = false) :
    ∃ marks, (top, marks) ∈ observed ∧ mark ∈ marks := by
  obtain ⟨i,marks,present,pinned⟩ := observed_filtered_weak_layout hit weak retained
  have size : (((tops 3 7).length + 95) / 96) = 14 := by simp [layouts_count]
  let j := Fin.cast size i
  have read : (top,marks) ∈ known j := by
    rw [← known_eq j]
    simpa only [j, Fin.val_cast, layouts_count] using present
  exact ⟨marks, List.mem_flatMap.mpr ⟨j, List.mem_finRange _, read⟩, pinned⟩

#print axioms weak_mem_observed

end ThirteenNoBeatLayout.A3B7
