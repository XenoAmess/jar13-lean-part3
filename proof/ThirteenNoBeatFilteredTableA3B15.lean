module

public import ThirteenNoBeatFilteredWeakSound
public meta import Mathlib.Tactic.FinCases
public import ThirteenNoBeatFilteredShard57
public import ThirteenNoBeatFilteredShard58
public import ThirteenNoBeatFilteredShard59

@[expose] public section

namespace ThirteenNoBeatLayout.A3B15

open FilteredShards

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem layouts_count : (tops 3 15).length = 495 := by decide +kernel

def known (chunk : Fin 6) : List (List Nat × List (Fin 13)) :=
  (![a3b15i0000, a3b15i0096, a3b15i0192, a3b15i0288, a3b15i0384, a3b15i0480]) chunk

theorem known_eq (i : Fin 6) :
    checkedFilteredShard 3 15 (96*i.val) (min 96 (495 - 96*i.val)) = known i := by
  fin_cases i
  · exact a3b15i0000_verified
  · exact a3b15i0096_verified
  · exact a3b15i0192_verified
  · exact a3b15i0288_verified
  · exact a3b15i0384_verified
  · exact a3b15i0480_verified

def observed : List (List Nat × List (Fin 13)) :=
  (List.finRange 6).flatMap known

theorem weak_mem_observed {top : List Nat} (hit : top ∈ tops 3 15)
    {mark : Fin 13} (weak : mark ∈ actualMarks (orderedRows 3 15 top))
    (retained : hasCategoricalMaximalPair 3 15 top = false) :
    ∃ marks, (top, marks) ∈ observed ∧ mark ∈ marks := by
  obtain ⟨i,marks,present,pinned⟩ := observed_filtered_weak_layout hit weak retained
  have size : (((tops 3 15).length + 95) / 96) = 6 := by simp [layouts_count]
  let j := Fin.cast size i
  have read : (top,marks) ∈ known j := by
    rw [← known_eq j]
    simpa only [j, Fin.val_cast, layouts_count] using present
  exact ⟨marks, List.mem_flatMap.mpr ⟨j, List.mem_finRange _, read⟩, pinned⟩

#print axioms weak_mem_observed

end ThirteenNoBeatLayout.A3B15
