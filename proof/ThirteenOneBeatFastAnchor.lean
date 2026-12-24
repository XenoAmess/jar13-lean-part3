module

public import ThirteenOneBeatCoreAnchoredCoordinates

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology

def anchorMatches {n : Nat} (r : Rows) (d : DownUpDescriptor) (w : Fin n) : Bool :=
  (d.below == extensionPrincipalLower n r w) || (d.above == extensionPrincipalUpper n r w)

private theorem masks_equal_of_bounded_bits {n a b : Nat} (smallA : a < 2^n) (smallB : b < 2^n)
    (bits : ∀ i : Fin n, a.testBit i.val = true ↔ b.testBit i.val = true) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases small : i < n
  · exact Bool.eq_iff_iff.mpr (bits ⟨i,small⟩)
  · have enough := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt small)
    exact (Nat.testBit_lt_two_pow (smallA.trans_le enough)).trans
      (Nat.testBit_lt_two_pow (smallB.trans_le enough)).symm

theorem anchorMatches_iff {n : Nat} {r : Rows} {d : DownUpDescriptor} (w : Fin n)
    (admissible : d.Admissible n r) : anchorMatches r d w = true ↔ AnchoredAt d r w := by
  rw [anchorMatches,Bool.or_eq_true,beq_iff_eq,beq_iff_eq]
  constructor
  · rintro (below | above)
    · right
      refine ⟨fun i => by rw [below]; exact testBit_principalLower r w i, ?_⟩
      intro i higher
      have witness : d.below.testBit w = true := by
        rw [below]
        exact (testBit_principalLower r w w).mpr (Or.inl rfl)
      exact admissible.2.2.2.2 w i witness higher
    · left
      refine ⟨fun i => by rw [above]; exact testBit_principalUpper r w i, ?_⟩
      intro i lower
      have witness : d.above.testBit w = true := by
        rw [above]
        exact (testBit_principalUpper r w w).mpr (Or.inl rfl)
      exact admissible.2.2.2.2 i w lower witness
  · rintro (⟨upper,_⟩ | ⟨lower,_⟩)
    · exact Or.inr (masks_equal_of_bounded_bits admissible.2.1 (principalUpper_bound r w)
        fun i => (upper i).trans (testBit_principalUpper r w i).symm)
    · exact Or.inl (masks_equal_of_bounded_bits admissible.1 (principalLower_bound r w)
        fun i => (lower i).trans (testBit_principalLower r w i).symm)

def anchoredLabels {n : Nat} (r : Rows) (d : DownUpDescriptor) : List (Fin n) :=
  (List.finRange n).filter (anchorMatches r d)

theorem anchor_mem_of_anchored {n : Nat} {r : Rows} (ord : StrictOrder n r)
    {d : DownUpDescriptor} (listed : d ∈ beatInsertionDescriptors n r) (mark : Fin n)
    (actual : AnchoredAt d r mark) : mark ∈ anchoredLabels r d :=
  List.mem_filter.mpr ⟨List.mem_finRange _, (anchorMatches_iff mark (beatInsertionDescriptors_sound ord listed).1).mpr actual⟩

#print axioms anchor_mem_of_anchored

end ThirteenNoBeatLayout.OneBeatCore
