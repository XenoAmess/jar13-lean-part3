module

public import FiniteTopologyDeepEightSaturatedCore
public import FiniteTopologyDeepEightRelabelIntermediate

@[expose] public section

namespace FiniteTopology.DeepEightScreen

open MarkedOrder Topology ObstructionStructure DeepEightSeedForms DeepEightCatalogue

set_option linter.style.haveILetI false

def SaturatedRowsCore {n : Nat} {r : Rows} (order : StrictOrder n r) : Prop :=
  letI : Fintype (CategoryOrder order) := Fintype.ofFinite _
  SaturatedEightCore (CategoryOrder order)

/-- A marked source with a twelve-point ordinary core is an actual
one-beat insertion into a witnessed four-lower-point layout. -/
theorem marked_deep_eight_one_beat_with_saturated_core
    (M : MarkedOrder.{0}) [Finite M.Point] (size : Nat.card M.Point = 13)
    (t : M.Point) (beat : UpBeat t ∨ DownBeat t) (core : NoBeat {p : M.Point // p ≠ t})
    (profile : HasAtlasProfile M 8 2 8 1) :
    ∃ base ∈ WeakDeletionAddFiveCoreLayout.validLayouts 8, ∃ seed : StrictOrder 12 base,
      SaturatedRowsCore seed ∧ ∃ d ∈ beatInsertionDescriptors 12 base,
        ∃ order : StrictOrder 13 (appendDownUp 12 base d),
          ∃ (mark : Fin 13) (labels : CategoryOrder order ≃o M.Point), labels mark = M.mark := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  let Q := {p : M.Point // p ≠ t}
  letI : Fintype Q := inferInstanceAs (Fintype {p : M.Point // p ≠ t})
  have notMarkedBeat := actual_deep_eight_mark_is_not_beat M profile
  obtain ⟨_, _, connectedM, ends⟩ := profile
  obtain ⟨weak, before, _⟩ := ends.holds
  have current : OrderCategoryDepthAt Q 2 2 8 2 := (orderCategoryDepthAt_iff_of_beatDeletion beat).mp before
  have sizeQ : Nat.card Q = 12 := by have counted := deleteNatCard_add_one t; change Nat.card Q + 1 = Nat.card M.Point at counted; omega
  haveI : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨base⟩ : Nonempty Q := inferInstance
  haveI : Nonempty Q := ⟨base⟩
  have linked : orderComponentCount Q = 1 := (orderComponentCount_beatFold beat).symm.trans connectedM
  have linkedQ := (orderComponentCount_eq_one_iff_connected base).mp linked
  have noIso := nontrivial_connected_no_isolated base linkedQ
  have mins : 3 ≤ (minima Q).card := deep_noBeat_minima_ge_three (P := Q) core noIso (firstCoverDenied_of_stable_depth_two current)
  have maxs : 8 ≤ (maxima Q).card :=
    Nat.le_of_not_gt (fun small => current.1.2 _ small categoricalCover_by_maximal_downsets)
  have hasMiddle : 0 < (middle Q).card := by
    by_contra! none
    have height : HeightLEOne Q := by
      intro a b c ab bc
      have inside : b ∈ middle Q :=
        mem_middle.mpr ⟨fun h => h.not_lt ab, fun h => h.not_lt bc⟩
      have zero : (middle Q).card = 0 := by omega
      exact (Finset.notMem_empty b) (Finset.card_eq_zero.mp zero ▸ inside)
    have unique := at_most_one_middle_beat_of_height_one_deletion height beat
    exact notMarkedBeat (weak_is_beat_of_unique_middle unique M.mark weak)
  have total := card_levels_without_isolated noIso
  rw [← Nat.card_eq_fintype_card, sizeQ] at total
  have independent {x y : Q} (hx : IsMiddle x) (hy : IsMiddle y) : ¬ x < y := by
    have equal := Finset.card_le_one.mp (by omega : (middle Q).card ≤ 1)
      x (mem_middle.mpr hx) y (mem_middle.mpr hy)
    exact fun lt => lt.ne equal
  obtain ⟨rows, present, seed, ⟨labels⟩⟩ := WeakDeletionAddFiveCoreLayout.covers_of_levels
    (P := Q) core noIso independent (by omega : (minima Q).card = 3)
    (by omega : (middle Q).card = 1) (Or.inl ⟨rfl,rfl⟩) (by omega : (maxima Q).card = 8)
  let pinned := encodePinnedDownUp seed t labels
  have emitted := pinned.mem_beatInsertionDescriptors beat
  have saturated : SaturatedEightCore Q := ⟨core, linked, by omega, current.1⟩
  let _ : Fintype (CategoryOrder seed) := Fintype.ofFinite _
  have normal : SaturatedRowsCore seed := saturated.of_orderIso labels
  exact ⟨rows, present, seed, normal, pinned.descriptor, emitted, pinned.order, pinned.iso.symm M.mark,
    pinned.iso, pinned.iso.apply_symm_apply M.mark⟩

/-- Presentations retain the structural necessary conditions on each
ordinary core before the optional beat insertions. -/
inductive DeepEightRawCoreInput : {r : Rows} → StrictOrder 13 r → Prop
  | noBeat {r} {ord : StrictOrder 13 r} (listed : r ∈ WeakDeletionAddFiveLayout.validLayouts 8)
      (core : SaturatedRowsCore ord) : DeepEightRawCoreInput ord
  | oneBeat {base d} {ord : StrictOrder 13 (appendDownUp 12 base d)}
      (listed : base ∈ WeakDeletionAddFiveCoreLayout.validLayouts 8)
      (beat : d ∈ beatInsertionDescriptors 12 base)
      (core : SaturatedRowsCore (preInsertionOrder ord)) : DeepEightRawCoreInput ord
  | twoBeats {r first second}
      {ord : StrictOrder 13 (appendDownUp 12 (appendDownUp 11 (rowsForSeed 8 r) first) second)}
      (large : 5 ≤ r) (bound : r ≤ 8)
      (beat₁ : first ∈ beatInsertionDescriptors 11 (rowsForSeed 8 r))
      (beat₂ : second ∈ beatInsertionDescriptors 12 (appendDownUp 11 (rowsForSeed 8 r) first)) :
      DeepEightRawCoreInput ord

/-- Every actual connected thirteen-point marked \((8,2)\to(8,1)\) realization
has a labelled presentation in one of the three finite source families. -/
theorem arbitrary_marked_deep_eight_saturated_normal_form
    (M : MarkedOrder.{0}) [Finite M.Point] (size : Nat.card M.Point = 13)
    (profile : HasAtlasProfile M 8 2 8 1) :
    ∃ rows, ∃ ord : StrictOrder 13 rows, DeepEightRawCoreInput ord ∧
      ∃ (mark : Fin 13) (label : CategoryOrder ord ≃o M.Point), label mark = M.mark := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  by_cases noSourceBeat : NoBeat M.Point
  · obtain ⟨rows, listed, ord, mark, label, matched⟩ :=
      marked_deep_eight_beat_free_normal_form M size noSourceBeat profile
    let _ : Fintype (CategoryOrder ord) := Fintype.ofFinite _
    have core := (saturatedCore_of_beat_free_source M size noSourceBeat profile).of_orderIso label
    exact ⟨rows, ord, .noBeat listed core, mark, label, matched⟩
  simp only [NoBeat, not_forall, not_and_or, not_not] at noSourceBeat
  obtain ⟨t, tBeat⟩ := noSourceBeat
  let Q := {p : M.Point // p ≠ t}
  letI : Fintype Q := inferInstanceAs (Fintype {p : M.Point // p ≠ t})
  by_cases noNextBeat : NoBeat Q
  · obtain ⟨base, listed, seed, saturated, d, beat, order, mark, label, matched⟩ :=
      marked_deep_eight_one_beat_with_saturated_core M size t tBeat noNextBeat profile
    exact ⟨appendDownUp 12 base d, order, .oneBeat listed beat saturated, mark, label, matched⟩
  simp only [NoBeat, not_forall, not_and_or, not_not] at noNextBeat
  obtain ⟨u, uBeat⟩ := noNextBeat
  let R := {z : Q // z ≠ u}
  letI : Fintype R := inferInstanceAs (Fintype {z : Q // z ≠ u})
  have sizeQ : Nat.card Q = 12 := by
    have count := deleteNatCard_add_one t
    change Nat.card Q + 1 = Nat.card M.Point at count
    omega
  have sizeR : Nat.card R = 11 := by
    have count := deleteNatCard_add_one u
    change Nat.card R + 1 = Nat.card Q at count
    omega
  rcases profile with ⟨_, _, conn, ends⟩
  obtain ⟨_, source, _⟩ := ends.holds
  have middle : OrderCategoryDepthAt Q 2 2 8 2 := (orderCategoryDepthAt_iff_of_beatDeletion tBeat).mp source
  have terminal : OrderCategoryDepthAt R 2 2 8 2 := (orderCategoryDepthAt_iff_of_beatDeletion uBeat).mp middle
  have connectedQ : orderComponentCount Q = 1 := (orderComponentCount_beatFold tBeat).symm.trans conn
  have connectedR : orderComponentCount R = 1 := (orderComponentCount_beatFold uBeat).symm.trans connectedQ
  have noBeatR : NoBeat R := by
    by_contra h
    simp only [NoBeat, not_forall, not_and_or, not_not] at h
    obtain ⟨v, vBeat⟩ := h
    have final := (orderCategoryDepthAt_iff_of_beatDeletion vBeat).mp terminal
    have linked := (orderComponentCount_beatFold vBeat).symm.trans connectedR
    have floor := deep_ordinary_eight_size_floor linked final
    have counted := deleteNatCard_add_one v
    rw [Nat.card_eq_fintype_card] at counted
    omega
  letI : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨base⟩ : Nonempty R := inferInstance
  haveI : Nonempty R := ⟨base⟩
  have notIsolated := nontrivial_connected_no_isolated base
    ((orderComponentCount_eq_one_iff_connected base).mp connectedR)
  have smallR : Fintype.card R = 11 := Nat.card_eq_fintype_card.symm.trans sizeR
  have absent := firstCoverDenied_of_stable_depth_two terminal
  obtain ⟨r, low, high, ⟨model⟩⟩ :=
    eleven_point_deep_eight_is_extremal R noBeatR notIsolated terminal.1 smallR absent
  obtain ⟨ordered, comparabilities⟩ := seedRowsChecked r high
  let seed := orderCheck_sound ordered
  let seedLabels : CategoryOrder seed ≃o R := (seedOrderIso seed comparabilities).symm.trans model.symm
  have atLeastFive : 5 ≤ r := by
    by_contra! small
    have first := seed_not_deep_below_five low (by omega) seed
    exact absent (first.of_homeomorph (lowerSetHomeomorph (barycentricOrderIso seedLabels.symm)))
  let undo₁ := encodePinnedDownUp seed u seedLabels
  let undo₂ := encodePinnedDownUp undo₁.order t undo₁.iso
  have family : DeepEightRawCoreInput undo₂.order :=
    .twoBeats atLeastFive high (undo₁.mem_beatInsertionDescriptors uBeat)
      (undo₂.mem_beatInsertionDescriptors tBeat)
  exact ⟨_, undo₂.order, family, undo₂.iso.symm M.mark, undo₂.iso, undo₂.iso.apply_symm_apply M.mark⟩

#print axioms marked_deep_eight_one_beat_with_saturated_core
#print axioms arbitrary_marked_deep_eight_saturated_normal_form

end FiniteTopology.DeepEightScreen
