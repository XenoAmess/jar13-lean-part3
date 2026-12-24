module

public import FiniteTopologyShallowSevenSixBeatDescriptorAt

public import FiniteTopologyDeepEightMarkedIrreducible436

@[expose] public section

namespace FiniteTopology

open MarkedOrder

theorem mem_beatInsertionDescriptors_iff_exists_at {n : Nat} {r : Rows} {d : DownUpDescriptor} :
    d ∈ beatInsertionDescriptors n r ↔ ∃ w : Fin n, d ∈ beatInsertionDescriptorsAt n r w := by
  change d ∈ (List.finRange n).flatMap (beatInsertionDescriptorsAt n r) ↔ _
  simp [List.mem_flatMap]

private theorem eq_bounded_masks_of_bits {n a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : ∀ i : Fin n, a.testBit i = true ↔ b.testBit i = true) : a = b := by
  apply maskFace_injective ha hb
  ext i
  exact mem_maskFace.trans ((h i).trans mem_maskFace.symm)

theorem PinnedDownUp.mem_beatInsertionDescriptorsAt {P : Type*} [PartialOrder P]
    {n : Nat} {r : Rows} {hr : StrictOrder n r} {x : P}
    {base : CategoryOrder hr ≃o {p : P // p ≠ x}}
    (pin : PinnedDownUp hr x base) (w : Fin n)
    (beat : BeatDominatedBy x (base (show CategoryOrder hr from w)).val) :
    pin.descriptor ∈ beatInsertionDescriptorsAt n r w := by
  let image (i : Fin n) := (base (show CategoryOrder hr from i)).val
  have relation (i j : Fin n) : strict r i j = true ↔ image i < image j := base.lt_iff_lt.symm
  have distinct : Function.Injective image := fun _ _ h => base.injective (Subtype.ext h)
  obtain ⟨loBound, hiBound, loClosed, hiClosed, _⟩ := pin.admissible
  rcases beat with ⟨upper, least⟩ | ⟨lower, greatest⟩
  · have principal : pin.descriptor.above = extensionPrincipalUpper n r w := by
      apply eq_bounded_masks_of_bits hiBound (principalUpper_bound r w)
      intro i
      rw [pin.above_iff, testBit_principalUpper, relation]
      change x < image i ↔ w = i ∨ image w < image i
      constructor
      · intro hit
        rcases le_iff_eq_or_lt.mp (least _ hit) with eq | lt
        · exact Or.inl (distinct eq)
        · exact Or.inr lt
      · rintro (rfl | lt)
        · exact upper
        · exact upper.trans lt
    have onSide : pin.descriptor.below ∈ extensionSubmasks (extensionBelow n r w) n := by
      refine mem_extensionSubmasks_iff.mpr ⟨loBound, subset_mask_of_bits loBound ?_⟩
      intro i hit
      rw [testBit_extensionBelow, relation]
      exact ((pin.below_iff i).mp hit).trans upper
    apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨pin.descriptor.below, List.mem_filter.mpr ⟨onSide, lowerMaskCheck_iff.mpr loClosed⟩,
      by cases h : pin.descriptor; simp_all⟩
  · have principal : pin.descriptor.below = extensionPrincipalLower n r w := by
      apply eq_bounded_masks_of_bits loBound (principalLower_bound r w)
      intro i
      rw [pin.below_iff, testBit_principalLower, relation]
      change image i < x ↔ i = w ∨ image i < image w
      constructor
      · intro hit
        rcases le_iff_eq_or_lt.mp (greatest _ hit) with eq | lt
        · exact Or.inl (distinct eq)
        · exact Or.inr lt
      · rintro (rfl | lt)
        · exact lower
        · exact lt.trans lower
    have onSide : pin.descriptor.above ∈ extensionSubmasks (extensionAbove n r w) n := by
      refine mem_extensionSubmasks_iff.mpr ⟨hiBound, subset_mask_of_bits hiBound ?_⟩
      intro i hit
      rw [testBit_extensionAbove, relation]
      exact lower.trans ((pin.above_iff i).mp hit)
    apply List.mem_append_left
    apply List.mem_map.mpr
    exact ⟨pin.descriptor.above, List.mem_filter.mpr ⟨onSide, upperMaskCheck_iff.mpr hiClosed⟩,
      by cases h : pin.descriptor; simp_all⟩

theorem beatInsertionDescriptorsAt_dominated {n : Nat} {r : Rows} {d : DownUpDescriptor}
    (order : StrictOrder (n + 1) (appendDownUp n r d)) {w : Fin n}
    (indexed : d ∈ beatInsertionDescriptorsAt n r w) :
    BeatDominatedBy (show CategoryOrder order from Fin.last n) (show CategoryOrder order from w.castSucc) := by
  rcases List.mem_append.mp indexed with lower | upper
  · obtain ⟨mask, _, rfl⟩ := List.mem_map.mp lower
    apply Or.inr
    constructor
    · change strict _ w.castSucc (Fin.last n) = true
      rw [appendDownUp_old_last]
      exact (testBit_principalLower r w w).mpr (Or.inl rfl)
    · change ∀ i : Fin (n + 1), strict _ i (Fin.last n) = true →
        i = w.castSucc ∨ strict _ i w.castSucc = true
      intro i
      induction i using Fin.lastCases with
      | last =>
        intro impossible
        exact False.elim (Bool.false_ne_true ((order.irrefl (Fin.last n)).symm.trans impossible))
      | cast i =>
        intro less
        rw [appendDownUp_old_last] at less
        rcases (testBit_principalLower r w i).mp less with rfl | strictLess
        · exact Or.inl rfl
        · exact Or.inr (by simpa only [appendDownUp_old_old] using strictLess)
  · obtain ⟨mask, _, rfl⟩ := List.mem_map.mp upper
    apply Or.inl
    constructor
    · change strict _ (Fin.last n) w.castSucc = true
      rw [appendDownUp_last_old]
      exact (testBit_principalUpper r w w).mpr (Or.inl rfl)
    · change ∀ i : Fin (n + 1), strict _ (Fin.last n) i = true →
        w.castSucc = i ∨ strict _ w.castSucc i = true
      intro i
      induction i using Fin.lastCases with
      | last =>
        intro impossible
        exact False.elim (Bool.false_ne_true ((order.irrefl (Fin.last n)).symm.trans impossible))
      | cast i =>
        intro less
        rw [appendDownUp_last_old] at less
        rcases (testBit_principalUpper r w i).mp less with rfl | strictLess
        · exact Or.inl rfl
        · exact Or.inr (by simpa only [appendDownUp_old_old] using strictLess)

theorem BeatDominatedBy.of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    {x y : P} (label : P ≃o Q) (beat : BeatDominatedBy x y) :
    BeatDominatedBy (label x) (label y) := by
  rcases beat with ⟨up, least⟩ | ⟨down, greatest⟩
  · refine Or.inl ⟨label.lt_iff_lt.mpr up, fun z hz => ?_⟩
    have pre : x < label.symm z := label.lt_iff_lt.mp (by simpa using hz)
    simpa using label.le_iff_le.mpr (least _ pre)
  · refine Or.inr ⟨label.lt_iff_lt.mpr down, fun z hz => ?_⟩
    have pre : label.symm z < x := label.lt_iff_lt.mp (by simpa using hz)
    simpa using label.le_iff_le.mpr (greatest _ pre)

/-- At this endpoint an appended beat vertex must fold to the actual mark. -/
theorem deep_eight_last_insertion_at_mark (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 13) (profile : HasAtlasProfile M 8 2 8 1)
    {r : Rows} {d : DownUpDescriptor} (order : StrictOrder 13 (appendDownUp 12 r d))
    (label : CategoryOrder order ≃o M.Point) {mark : Fin 13} (markMatches : label mark = M.mark)
    (listed : d ∈ beatInsertionDescriptors 12 r) :
    ∃ w : Fin 12, mark = w.castSucc ∧ d ∈ beatInsertionDescriptorsAt 12 r w := by
  obtain ⟨w, atW⟩ := mem_beatInsertionDescriptors_iff_exists_at.mp listed
  have beat := (beatInsertionDescriptorsAt_dominated order atW).of_orderIso label
  exact ⟨w, label.injective (markMatches.trans
    (deep_eight_ordinary_beat_dominator_eq_mark M size profile beat).symm), atW⟩

#print axioms mem_beatInsertionDescriptors_iff_exists_at
#print axioms PinnedDownUp.mem_beatInsertionDescriptorsAt
#print axioms beatInsertionDescriptorsAt_dominated
#print axioms deep_eight_last_insertion_at_mark

end FiniteTopology
