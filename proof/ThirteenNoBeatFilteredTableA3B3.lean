module

public import ThirteenNoBeatFilteredWeakSound
public meta import Mathlib.Tactic.FinCases
public import ThirteenNoBeatFilteredShard00
public import ThirteenNoBeatFilteredShard01
public import ThirteenNoBeatFilteredShard02
public import ThirteenNoBeatFilteredShard03
public import ThirteenNoBeatFilteredShard04
public import ThirteenNoBeatFilteredShard05
public import ThirteenNoBeatFilteredShard06
public import ThirteenNoBeatFilteredShard07
public import ThirteenNoBeatFilteredShard08
public import ThirteenNoBeatFilteredShard09
public import ThirteenNoBeatFilteredShard10
public import ThirteenNoBeatFilteredShard11
public import ThirteenNoBeatFilteredShard12
public import ThirteenNoBeatFilteredShard13
public import ThirteenNoBeatFilteredShard14
public import ThirteenNoBeatFilteredShard15
public import ThirteenNoBeatFilteredShard16
public import ThirteenNoBeatFilteredShard17
public import ThirteenNoBeatFilteredShard18
public import ThirteenNoBeatFilteredShard19
public import ThirteenNoBeatFilteredShard20
public import ThirteenNoBeatFilteredShard21
public import ThirteenNoBeatFilteredShard22
public import ThirteenNoBeatFilteredShard23
public import ThirteenNoBeatFilteredShard24
public import ThirteenNoBeatFilteredShard25
public import ThirteenNoBeatFilteredShard26
public import ThirteenNoBeatFilteredShard27
public import ThirteenNoBeatFilteredShard28
public import ThirteenNoBeatFilteredShard29
public import ThirteenNoBeatFilteredShard30
public import ThirteenNoBeatFilteredShard31
public import ThirteenNoBeatFilteredShard32
public import ThirteenNoBeatFilteredShard33

@[expose] public section

namespace ThirteenNoBeatLayout.A3B3

open FilteredShards

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem layouts_count : (tops 3 3).length = 6435 := by decide +kernel

def known (chunk : Fin 68) : List (List Nat × List (Fin 13)) :=
  (![a3b3i0000, a3b3i0096, a3b3i0192, a3b3i0288, a3b3i0384, a3b3i0480, a3b3i0576, a3b3i0672, a3b3i0768, a3b3i0864, a3b3i0960, a3b3i1056, a3b3i1152, a3b3i1248, a3b3i1344, a3b3i1440, a3b3i1536, a3b3i1632, a3b3i1728, a3b3i1824, a3b3i1920, a3b3i2016, a3b3i2112, a3b3i2208, a3b3i2304, a3b3i2400, a3b3i2496, a3b3i2592, a3b3i2688, a3b3i2784, a3b3i2880, a3b3i2976, a3b3i3072, a3b3i3168, a3b3i3264, a3b3i3360, a3b3i3456, a3b3i3552, a3b3i3648, a3b3i3744, a3b3i3840, a3b3i3936, a3b3i4032, a3b3i4128, a3b3i4224, a3b3i4320, a3b3i4416, a3b3i4512, a3b3i4608, a3b3i4704, a3b3i4800, a3b3i4896, a3b3i4992, a3b3i5088, a3b3i5184, a3b3i5280, a3b3i5376, a3b3i5472, a3b3i5568, a3b3i5664, a3b3i5760, a3b3i5856, a3b3i5952, a3b3i6048, a3b3i6144, a3b3i6240, a3b3i6336, a3b3i6432]) chunk

theorem known_eq (i : Fin 68) :
    checkedFilteredShard 3 3 (96*i.val) (min 96 (6435 - 96*i.val)) = known i := by
  fin_cases i
  · exact a3b3i0000_verified
  · exact a3b3i0096_verified
  · exact a3b3i0192_verified
  · exact a3b3i0288_verified
  · exact a3b3i0384_verified
  · exact a3b3i0480_verified
  · exact a3b3i0576_verified
  · exact a3b3i0672_verified
  · exact a3b3i0768_verified
  · exact a3b3i0864_verified
  · exact a3b3i0960_verified
  · exact a3b3i1056_verified
  · exact a3b3i1152_verified
  · exact a3b3i1248_verified
  · exact a3b3i1344_verified
  · exact a3b3i1440_verified
  · exact a3b3i1536_verified
  · exact a3b3i1632_verified
  · exact a3b3i1728_verified
  · exact a3b3i1824_verified
  · exact a3b3i1920_verified
  · exact a3b3i2016_verified
  · exact a3b3i2112_verified
  · exact a3b3i2208_verified
  · exact a3b3i2304_verified
  · exact a3b3i2400_verified
  · exact a3b3i2496_verified
  · exact a3b3i2592_verified
  · exact a3b3i2688_verified
  · exact a3b3i2784_verified
  · exact a3b3i2880_verified
  · exact a3b3i2976_verified
  · exact a3b3i3072_verified
  · exact a3b3i3168_verified
  · exact a3b3i3264_verified
  · exact a3b3i3360_verified
  · exact a3b3i3456_verified
  · exact a3b3i3552_verified
  · exact a3b3i3648_verified
  · exact a3b3i3744_verified
  · exact a3b3i3840_verified
  · exact a3b3i3936_verified
  · exact a3b3i4032_verified
  · exact a3b3i4128_verified
  · exact a3b3i4224_verified
  · exact a3b3i4320_verified
  · exact a3b3i4416_verified
  · exact a3b3i4512_verified
  · exact a3b3i4608_verified
  · exact a3b3i4704_verified
  · exact a3b3i4800_verified
  · exact a3b3i4896_verified
  · exact a3b3i4992_verified
  · exact a3b3i5088_verified
  · exact a3b3i5184_verified
  · exact a3b3i5280_verified
  · exact a3b3i5376_verified
  · exact a3b3i5472_verified
  · exact a3b3i5568_verified
  · exact a3b3i5664_verified
  · exact a3b3i5760_verified
  · exact a3b3i5856_verified
  · exact a3b3i5952_verified
  · exact a3b3i6048_verified
  · exact a3b3i6144_verified
  · exact a3b3i6240_verified
  · exact a3b3i6336_verified
  · exact a3b3i6432_verified

def observed : List (List Nat × List (Fin 13)) :=
  (List.finRange 68).flatMap known

theorem weak_mem_observed {top : List Nat} (hit : top ∈ tops 3 3)
    {mark : Fin 13} (weak : mark ∈ actualMarks (orderedRows 3 3 top))
    (retained : hasCategoricalMaximalPair 3 3 top = false) :
    ∃ marks, (top, marks) ∈ observed ∧ mark ∈ marks := by
  obtain ⟨i,marks,present,pinned⟩ := observed_filtered_weak_layout hit weak retained
  have size : (((tops 3 3).length + 95) / 96) = 68 := by simp [layouts_count]
  let j := Fin.cast size i
  have read : (top,marks) ∈ known j := by
    rw [← known_eq j]
    simpa only [j, Fin.val_cast, layouts_count] using present
  exact ⟨marks, List.mem_flatMap.mpr ⟨j, List.mem_finRange _, read⟩, pinned⟩

#print axioms weak_mem_observed

end ThirteenNoBeatLayout.A3B3
