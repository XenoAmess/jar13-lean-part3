module

public import ThirteenNoBeatFilteredWeakSound
public meta import Mathlib.Tactic.FinCases
public import ThirteenNoBeatFilteredShard34
public import ThirteenNoBeatFilteredShard35
public import ThirteenNoBeatFilteredShard36
public import ThirteenNoBeatFilteredShard37
public import ThirteenNoBeatFilteredShard38
public import ThirteenNoBeatFilteredShard39
public import ThirteenNoBeatFilteredShard40
public import ThirteenNoBeatFilteredShard41
public import ThirteenNoBeatFilteredShard42
public import ThirteenNoBeatFilteredShard43
public import ThirteenNoBeatFilteredShard44
public import ThirteenNoBeatFilteredShard45
public import ThirteenNoBeatFilteredShard46
public import ThirteenNoBeatFilteredShard47
public import ThirteenNoBeatFilteredShard48
public import ThirteenNoBeatFilteredShard49

@[expose] public section

namespace ThirteenNoBeatLayout.A3B5

open FilteredShards

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem layouts_count : (tops 3 5).length = 3003 := by decide +kernel

def known (chunk : Fin 32) : List (List Nat × List (Fin 13)) :=
  (![a3b5i0000, a3b5i0096, a3b5i0192, a3b5i0288, a3b5i0384, a3b5i0480, a3b5i0576, a3b5i0672, a3b5i0768, a3b5i0864, a3b5i0960, a3b5i1056, a3b5i1152, a3b5i1248, a3b5i1344, a3b5i1440, a3b5i1536, a3b5i1632, a3b5i1728, a3b5i1824, a3b5i1920, a3b5i2016, a3b5i2112, a3b5i2208, a3b5i2304, a3b5i2400, a3b5i2496, a3b5i2592, a3b5i2688, a3b5i2784, a3b5i2880, a3b5i2976]) chunk

theorem known_eq (i : Fin 32) :
    checkedFilteredShard 3 5 (96*i.val) (min 96 (3003 - 96*i.val)) = known i := by
  fin_cases i
  · exact a3b5i0000_verified
  · exact a3b5i0096_verified
  · exact a3b5i0192_verified
  · exact a3b5i0288_verified
  · exact a3b5i0384_verified
  · exact a3b5i0480_verified
  · exact a3b5i0576_verified
  · exact a3b5i0672_verified
  · exact a3b5i0768_verified
  · exact a3b5i0864_verified
  · exact a3b5i0960_verified
  · exact a3b5i1056_verified
  · exact a3b5i1152_verified
  · exact a3b5i1248_verified
  · exact a3b5i1344_verified
  · exact a3b5i1440_verified
  · exact a3b5i1536_verified
  · exact a3b5i1632_verified
  · exact a3b5i1728_verified
  · exact a3b5i1824_verified
  · exact a3b5i1920_verified
  · exact a3b5i2016_verified
  · exact a3b5i2112_verified
  · exact a3b5i2208_verified
  · exact a3b5i2304_verified
  · exact a3b5i2400_verified
  · exact a3b5i2496_verified
  · exact a3b5i2592_verified
  · exact a3b5i2688_verified
  · exact a3b5i2784_verified
  · exact a3b5i2880_verified
  · exact a3b5i2976_verified

def observed : List (List Nat × List (Fin 13)) :=
  (List.finRange 32).flatMap known

theorem weak_mem_observed {top : List Nat} (hit : top ∈ tops 3 5)
    {mark : Fin 13} (weak : mark ∈ actualMarks (orderedRows 3 5 top))
    (retained : hasCategoricalMaximalPair 3 5 top = false) :
    ∃ marks, (top, marks) ∈ observed ∧ mark ∈ marks := by
  obtain ⟨i,marks,present,pinned⟩ := observed_filtered_weak_layout hit weak retained
  have size : (((tops 3 5).length + 95) / 96) = 32 := by simp [layouts_count]
  let j := Fin.cast size i
  have read : (top,marks) ∈ known j := by
    rw [← known_eq j]
    simpa only [j, Fin.val_cast, layouts_count] using present
  exact ⟨marks, List.mem_flatMap.mpr ⟨j, List.mem_finRange _, read⟩, pinned⟩

#print axioms weak_mem_observed

end ThirteenNoBeatLayout.A3B5
