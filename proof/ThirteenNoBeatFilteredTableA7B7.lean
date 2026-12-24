module

public import ThirteenNoBeatFilteredWeakSound
public meta import Mathlib.Tactic.FinCases
public import ThirteenNoBeatFilteredShard60
public import ThirteenNoBeatFilteredShard61
public import ThirteenNoBeatFilteredShard62

@[expose] public section

namespace ThirteenNoBeatLayout.A7B7

open FilteredShards

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem layouts_count : (tops 7 7).length = 495 := by decide +kernel

def known (chunk : Fin 6) : List (List Nat × List (Fin 13)) :=
  (![a7b7i0000, a7b7i0096, a7b7i0192, a7b7i0288, a7b7i0384, a7b7i0480]) chunk

theorem known_eq (i : Fin 6) :
    checkedFilteredShard 7 7 (96*i.val) (min 96 (495 - 96*i.val)) = known i := by
  fin_cases i
  · exact a7b7i0000_verified
  · exact a7b7i0096_verified
  · exact a7b7i0192_verified
  · exact a7b7i0288_verified
  · exact a7b7i0384_verified
  · exact a7b7i0480_verified

def observed : List (List Nat × List (Fin 13)) :=
  (List.finRange 6).flatMap known

theorem weak_mem_observed {top : List Nat} (hit : top ∈ tops 7 7)
    {mark : Fin 13} (weak : mark ∈ actualMarks (orderedRows 7 7 top))
    (retained : hasCategoricalMaximalPair 7 7 top = false) :
    ∃ marks, (top, marks) ∈ observed ∧ mark ∈ marks := by
  obtain ⟨i,marks,present,pinned⟩ := observed_filtered_weak_layout hit weak retained
  have size : (((tops 7 7).length + 95) / 96) = 6 := by simp [layouts_count]
  let j := Fin.cast size i
  have read : (top,marks) ∈ known j := by
    rw [← known_eq j]
    simpa only [j, Fin.val_cast, layouts_count] using present
  exact ⟨marks, List.mem_flatMap.mpr ⟨j, List.mem_finRange _, read⟩, pinned⟩

#print axioms weak_mem_observed

end ThirteenNoBeatLayout.A7B7
