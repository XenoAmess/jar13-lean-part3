module

public import FiniteTopologyModernThirteenDeepSevenSameCoreBank
public import FiniteTopologyModernThirteenDeepSevenSameThreeBeatNormalForm

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

open Topology ObstructionStructure DeepEightSeedForms

set_option linter.style.haveILetI false
set_option maxHeartbeats 0
set_option maxRecDepth 24000

/-- For cores of size 11, 12 or 13 the only maxima counts needed are seven and eight. -/
def fixedCoreBank (size : Nat) : List Rows :=
  coreBank (size - 7) 7 ++ coreBank (size - 8) 8

theorem fixedCoreBank_complete (P : Type*) [PartialOrder P] [Fintype P] [DecidableEq P]
    {n : Nat} (size : Fintype.card P = n) (large : 8 ≤ n)
    (peaks : (maxima P).card = 7 ∨ (maxima P).card = 8)
    (linked : orderComponentCount P = 1) (core : NoBeat P) :
    ∃ r ∈ fixedCoreBank n, ∃ ord : StrictOrder n r, Nonempty (CategoryOrder ord ≃o P) := by
  have forCount {k : Nat} (count : (maxima P).card = k) (bound : k ≤ n)
      (included : ∀ ⦃r⦄, r ∈ coreBank (n-k) k → r ∈ fixedCoreBank n) :
      ∃ r ∈ fixedCoreBank n, ∃ ord : StrictOrder n r, Nonempty (CategoryOrder ord ≃o P) := by
    have join : n-k+k = n := Nat.sub_add_cancel bound
    obtain ⟨r, listed, ord, iso⟩ :=
      coreBank_complete P (size.trans join.symm) count (by omega) linked core
    have assembled : ∃ ord : StrictOrder (n-k+k) r, Nonempty (CategoryOrder ord ≃o P) := ⟨ord,iso⟩
    exact ⟨r, included listed, join ▸ assembled⟩
  rcases peaks with seven | eight
  · exact forCount seven (by omega) (fun {_} listed => List.mem_append_left _ listed)
  · exact forCount eight large (fun {_} listed => List.mem_append_right _ listed)

inductive RawIrreducible : Rows → Fin 13 → Prop
  | zero {rows mark} (core : rows ∈ fixedCoreBank 13) : RawIrreducible rows mark
  | one {core d} {mark : Fin 12} (listed : core ∈ fixedCoreBank 12)
      (anchor : d ∈ beatInsertionDescriptorsAt 12 core mark) :
      RawIrreducible (appendDownUp 12 core d) mark.castSucc
  | two {core d₁ d₂} {mark : Fin 12} (listed : core ∈ fixedCoreBank 11)
      (first : d₁ ∈ beatInsertionDescriptors 11 core)
      (anchor : d₂ ∈ beatInsertionDescriptorsAt 12 (appendDownUp 11 core d₁) mark) :
      RawIrreducible (appendDownUp 12 (appendDownUp 11 core d₁) d₂) mark.castSucc
  | three {r d₁ d₂ d₃} {mark : Fin 12} (floor : 5 ≤ r) (bound : r ≤ 7)
      (first : d₁ ∈ beatInsertionDescriptors 10 (rowsForSeed 7 r))
      (second : d₂ ∈ beatInsertionDescriptors 11 (appendDownUp 10 (rowsForSeed 7 r) d₁))
      (anchor : d₃ ∈ beatInsertionDescriptorsAt 12
        (appendDownUp 11 (appendDownUp 10 (rowsForSeed 7 r) d₁) d₂) mark) :
      RawIrreducible
        (appendDownUp 12 (appendDownUp 11 (appendDownUp 10 (rowsForSeed 7 r) d₁) d₂) d₃)
        mark.castSucc

/-- Every actual irreducible source has coordinates in one of the four finite core families. -/
theorem irreducible_normal_form (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 13) (actual : HasAtlasProfile M 7 2 7 1)
    (irreducible : NoSameColorBeat (fun p : M.Point => p = M.mark)) :
    ∃ rows mark, RawIrreducible rows mark ∧
      ∃ ord : StrictOrder 13 rows, ∃ label : CategoryOrder ord ≃o M.Point, label mark = M.mark := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  have sz : Fintype.card M.Point = 13 := Nat.card_eq_fintype_card.symm.trans size
  have linked := actual.2.choose_spec.1
  by_cases noBeat : NoBeat M.Point
  · have geometric := beat_free_source_levels M sz noBeat actual
    have peaks : (maxima M.Point).card = 7 ∨ (maxima M.Point).card = 8 := by
      rcases geometric with low | high | low
      · exact Or.inl (congrArg (fun t : Nat × Nat × Nat => t.2.1) low)
      · exact Or.inr (congrArg (fun t : Nat × Nat × Nat => t.2.1) high)
      · exact Or.inl (congrArg (fun t : Nat × Nat × Nat => t.2.1) low)
    obtain ⟨rows, kept, ord, ⟨labels⟩⟩ := fixedCoreBank_complete M.Point sz (by decide) peaks linked noBeat
    exact ⟨rows, labels.symm M.mark, .zero kept, ord, labels, labels.apply_symm_apply M.mark⟩
  simp only [NoBeat, not_forall, not_and_or, not_not] at noBeat
  obtain ⟨x, first⟩ := noBeat
  let Q := {p : M.Point // p ≠ x}
  have away : M.mark ≠ x := fun eq => actual.mark_nonbeat M (eq.symm ▸ first)
  have dominated : BeatDominatedBy x M.mark := by
    have existsDom : ∃ d, BeatDominatedBy x d := by
      rcases first with ⟨d, side, bound⟩ | ⟨d, side, bound⟩
      · exact ⟨d, Or.inl ⟨side, bound⟩⟩
      · exact ⟨d, Or.inr ⟨side, bound⟩⟩
    obtain ⟨d, chosen⟩ := existsDom
    exact irreducible_beat_dominator_eq_mark M actual irreducible chosen ▸ chosen
  have countQ : Nat.card Q = 12 := by
    have tally : Nat.card Q + 1 = Nat.card M.Point := deleteNatCard_add_one x
    omega
  have linkedQ : orderComponentCount Q = 1 := (orderComponentCount_beatFold first).symm.trans linked
  by_cases noBeatQ : NoBeat Q
  · have levels := one_beat_core_levels M sz actual x first noBeatQ
    have peaks : (maxima Q).card = 7 ∨ (maxima Q).card = 8 := by
      rcases levels with low | high | low
      · exact Or.inl (congrArg (fun t : Nat × Nat × Nat => t.2.1) low)
      · exact Or.inr (congrArg (fun t : Nat × Nat × Nat => t.2.1) high)
      · exact Or.inl (congrArg (fun t : Nat × Nat × Nat => t.2.1) low)
    have nQ : Fintype.card Q = 12 := Nat.card_eq_fintype_card.symm.trans countQ
    obtain ⟨rows, kept, ord, ⟨labels⟩⟩ := fixedCoreBank_complete Q nQ (by decide) peaks linkedQ noBeatQ
    let added := encodePinnedDownUp ord x labels
    let mark := labels.symm ⟨M.mark,away⟩
    have pin : labels mark = ⟨M.mark,away⟩ := labels.apply_symm_apply _
    have insertion : added.descriptor ∈ beatInsertionDescriptorsAt 12 rows mark := by
      apply added.mem_beatInsertionDescriptorsAt mark
      rw [pin]
      exact dominated
    exact ⟨_, mark.castSucc, .one kept insertion, added.order, added.iso,
      (added.old mark).trans (congrArg Subtype.val pin)⟩
  simp only [NoBeat, not_forall, not_and_or, not_not] at noBeatQ
  obtain ⟨y, second⟩ := noBeatQ
  let R := {p : Q // p ≠ y}
  by_cases noBeatR : NoBeat R
  · have countR : Nat.card R = 11 := by
      have tally : Nat.card R + 1 = Nat.card Q := deleteNatCard_add_one y
      omega
    have nR : Fintype.card R = 11 := Nat.card_eq_fintype_card.symm.trans countR
    have linkedR : orderComponentCount R = 1 := (orderComponentCount_beatFold second).symm.trans linkedQ
    have source : OrderCategoryDepthAt M.Point 2 2 7 2 := actual.2.choose_spec.2.holds.2.1
    have profQ : OrderCategoryDepthAt Q 2 2 7 2 := (orderCategoryDepthAt_iff_of_beatDeletion first).mp source
    have profR : OrderCategoryDepthAt R 2 2 7 2 := (orderCategoryDepthAt_iff_of_beatDeletion second).mp profQ
    have levels := deep_seven_eleven_point_core_levels noBeatR linkedR profR nR
    have peaks : (maxima R).card = 7 ∨ (maxima R).card = 8 := by
      rcases levels with low | high | low
      · exact Or.inl (congrArg (fun t : Nat × Nat × Nat => t.2.1) low)
      · exact Or.inr (congrArg (fun t : Nat × Nat × Nat => t.2.1) high)
      · exact Or.inl (congrArg (fun t : Nat × Nat × Nat => t.2.1) low)
    obtain ⟨rows, kept, ord, ⟨labels⟩⟩ := fixedCoreBank_complete R nR (by decide) peaks linkedR noBeatR
    let addedY := encodePinnedDownUp ord y labels
    let addedX := encodePinnedDownUp addedY.order x addedY.iso
    let mark := addedY.iso.symm ⟨M.mark,away⟩
    have pin : addedY.iso mark = ⟨M.mark,away⟩ := addedY.iso.apply_symm_apply _
    have lastInsertion : addedX.descriptor ∈
        beatInsertionDescriptorsAt 12 (appendDownUp 11 rows addedY.descriptor) mark := by
      apply addedX.mem_beatInsertionDescriptorsAt mark
      rw [pin]
      exact dominated
    exact ⟨_, mark.castSucc, .two kept (addedY.mem_beatInsertionDescriptors second) lastInsertion,
      addedX.order, addedX.iso, (addedX.old mark).trans (congrArg Subtype.val pin)⟩
  simp only [NoBeat, not_forall, not_and_or, not_not] at noBeatR
  obtain ⟨z, third⟩ := noBeatR
  obtain ⟨r, low, high, da, firstListed, db, secondListed, mark, dc, anchored, ord, labels, pinned⟩ :=
    three_beat_normal_form M size actual irreducible x first y second z third
  exact ⟨_, mark.castSucc, .three low high firstListed secondListed anchored, ord, labels, pinned⟩

#print axioms fixedCoreBank_complete
#print axioms irreducible_normal_form

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

