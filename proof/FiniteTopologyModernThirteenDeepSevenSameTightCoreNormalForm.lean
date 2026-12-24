module

public import FiniteTopologyModernThirteenDeepSevenSameIrreducibleNormalForm

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

open Topology ObstructionStructure DeepEightSeedForms

set_option linter.style.haveILetI false
set_option maxHeartbeats 0
set_option maxRecDepth 24000

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

private theorem markedFinsetCardCongr {P Q : Type*} [Fintype P] [Fintype Q] [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (A : Finset P) (B : Finset Q) (same : ∀ x, x ∈ A ↔ e x ∈ B) :
    A.card = B.card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquiv e.toEquiv same)

private theorem coreIsMinCongr {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (x : P) : IsMin x ↔ IsMin (e x) := by
  rw [isMin_iff_forall_not_lt,isMin_iff_forall_not_lt]
  constructor
  · intro minimal y
    rw [← e.apply_symm_apply y,e.lt_iff_lt]
    exact minimal _
  · intro minimal y less
    exact minimal (e y) (e.lt_iff_lt.mpr less)

private theorem coreIsMaxCongr {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (x : P) : IsMax x ↔ IsMax (e x) :=
  coreIsMinCongr e.dual x

/-- The ordinary core preserves the source profile, connectivity, and bounds
on the minimum and internal vertices used in the larger-core scan. -/
def LargeCoreCondition (n : Nat) (rows : Rows) : Prop :=
  rows ∈ fixedCoreBank n ∧
    ∃ ord : StrictOrder n rows, NoBeat (CategoryOrder ord) ∧
      orderComponentCount (CategoryOrder ord) = 1 ∧
      OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 ∧
      3 ≤ (minima (CategoryOrder ord)).card ∧
      n - 11 ≤ (middle (CategoryOrder ord)).card

theorem LargeCoreCondition.of_orderIso {P : Type*} [Fintype P] [DecidableEq P] [PartialOrder P]
    {n : Nat} {rows : Rows} (listed : rows ∈ fixedCoreBank n)
    (ord : StrictOrder n rows) (e : CategoryOrder ord ≃o P)
    (core : NoBeat P) (connected : orderComponentCount P = 1)
    (profile : OrderCategoryDepthAt P 2 2 7 2)
    (low : 3 ≤ (minima P).card) (inner : n - 11 ≤ (middle P).card) : LargeCoreCondition n rows := by
  have minSize := markedFinsetCardCongr e (minima (CategoryOrder ord)) (minima P)
    (fun x => mem_minima.trans ((coreIsMinCongr e x).trans mem_minima.symm))
  have midSize := markedFinsetCardCongr e (middle (CategoryOrder ord)) (middle P) (by
    intro x
    simp only [mem_middle, IsMiddle, coreIsMinCongr e x, coreIsMaxCongr e x])
  exact ⟨listed,ord,(noBeat_orderIso_iff e).mpr core,
    (orderComponentCount_congr e).trans connected,profile.of_orderIso e,
    minSize.symm ▸ low,midSize.symm ▸ inner⟩

inductive TightRawIrreducible : Rows → Fin 13 → Prop
  | zero {rows mark} (core : LargeCoreCondition 13 rows) : TightRawIrreducible rows mark
  | one {core d} {mark : Fin 12} (conditions : LargeCoreCondition 12 core)
      (anchor : d ∈ beatInsertionDescriptorsAt 12 core mark) :
      TightRawIrreducible (appendDownUp 12 core d) mark.castSucc
  | two {core d₁ d₂} {mark : Fin 12} (conditions : LargeCoreCondition 11 core)
      (first : d₁ ∈ beatInsertionDescriptors 11 core)
      (anchor : d₂ ∈ beatInsertionDescriptorsAt 12 (appendDownUp 11 core d₁) mark) :
      TightRawIrreducible (appendDownUp 12 (appendDownUp 11 core d₁) d₂) mark.castSucc
  | three {r d₁ d₂ d₃} {mark : Fin 12} (floor : 5 ≤ r) (bound : r ≤ 7)
      (first : d₁ ∈ beatInsertionDescriptors 10 (rowsForSeed 7 r))
      (second : d₂ ∈ beatInsertionDescriptors 11 (appendDownUp 10 (rowsForSeed 7 r) d₁))
      (anchor : d₃ ∈ beatInsertionDescriptorsAt 12
        (appendDownUp 11 (appendDownUp 10 (rowsForSeed 7 r) d₁) d₂) mark) :
      TightRawIrreducible
        (appendDownUp 12 (appendDownUp 11 (appendDownUp 10 (rowsForSeed 7 r) d₁) d₂) d₃)
        mark.castSucc


theorem tight_irreducible_normal_form (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 13) (actual : HasAtlasProfile M 7 2 7 1)
    (irreducible : NoSameColorBeat (fun p : M.Point => p = M.mark)) :
    ∃ rows mark, TightRawIrreducible rows mark ∧
      ∃ ord : StrictOrder 13 rows, ∃ label : CategoryOrder ord ≃o M.Point, label mark = M.mark := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  have sz : Fintype.card M.Point = 13 := Nat.card_eq_fintype_card.symm.trans size
  have linked := actual.2.choose_spec.1
  by_cases noBeat : NoBeat M.Point
  · have geometric := beat_free_source_levels M sz noBeat actual
    have bounds : 3 ≤ (minima M.Point).card ∧ 13 - 11 ≤ (middle M.Point).card := by
      simp only [Prod.mk.injEq] at geometric
      omega
    have peaks : (maxima M.Point).card = 7 ∨ (maxima M.Point).card = 8 := by
      rcases geometric with low | high | low
      · exact Or.inl (congrArg (fun t : Nat × Nat × Nat => t.2.1) low)
      · exact Or.inr (congrArg (fun t : Nat × Nat × Nat => t.2.1) high)
      · exact Or.inl (congrArg (fun t : Nat × Nat × Nat => t.2.1) low)
    obtain ⟨rows, kept, ord, ⟨labels⟩⟩ := fixedCoreBank_complete M.Point sz (by decide) peaks linked noBeat
    have profile : OrderCategoryDepthAt M.Point 2 2 7 2 := actual.2.choose_spec.2.holds.2.1
    have conditions := LargeCoreCondition.of_orderIso kept ord labels noBeat linked profile bounds.1 bounds.2
    exact ⟨rows, labels.symm M.mark, .zero conditions, ord, labels, labels.apply_symm_apply M.mark⟩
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
    have bounds : 3 ≤ (minima Q).card ∧ 12 - 11 ≤ (middle Q).card := by
      change ((minima Q).card, (maxima Q).card, (middle Q).card) = (3,7,2) ∨
        ((minima Q).card, (maxima Q).card, (middle Q).card) = (3,8,1) ∨
        ((minima Q).card, (maxima Q).card, (middle Q).card) = (4,7,1) at levels
      simp only [Prod.mk.injEq] at levels
      omega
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
    have profile : OrderCategoryDepthAt M.Point 2 2 7 2 := actual.2.choose_spec.2.holds.2.1
    have profQ : OrderCategoryDepthAt Q 2 2 7 2 := (orderCategoryDepthAt_iff_of_beatDeletion first).mp profile
    have conditions := LargeCoreCondition.of_orderIso kept ord labels noBeatQ linkedQ profQ bounds.1 bounds.2
    exact ⟨_, mark.castSucc, .one conditions insertion, added.order, added.iso,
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
    have bounds : 3 ≤ (minima R).card := by
      simp only [Prod.mk.injEq] at levels
      omega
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
    have conditions := LargeCoreCondition.of_orderIso kept ord labels noBeatR linkedR profR bounds (by simp)
    exact ⟨_, mark.castSucc, .two conditions (addedY.mem_beatInsertionDescriptors second) lastInsertion,
      addedX.order, addedX.iso, (addedX.old mark).trans (congrArg Subtype.val pin)⟩
  simp only [NoBeat, not_forall, not_and_or, not_not] at noBeatR
  obtain ⟨z, third⟩ := noBeatR
  obtain ⟨r, low, high, da, firstListed, db, secondListed, mark, dc, anchored, ord, labels, pinned⟩ :=
    three_beat_normal_form M size actual irreducible x first y second z third
  exact ⟨_, mark.castSucc, .three low high firstListed secondListed anchored, ord, labels, pinned⟩

#print axioms LargeCoreCondition.of_orderIso
#print axioms tight_irreducible_normal_form

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame