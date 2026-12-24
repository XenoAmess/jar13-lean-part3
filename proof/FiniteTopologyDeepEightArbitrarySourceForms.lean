module

public import FiniteTopologyDeepEightOneBeatNormalForm
public import FiniteTopologyDeepEightOrdinaryBeatPath
public import FiniteTopologyDeepEightElevenPointModel
public import FiniteTopologyDeepEightElevenSeedForms

@[expose] public section

namespace FiniteTopology

open Topology MarkedOrder DeepEightSeedForms

/-- The three ordinary-core cases used by the native deep-eight scans. -/
inductive DeepEightRawInput : Rows → Prop
  | noBeat {r} (listed : r ∈ WeakDeletionAddFiveLayout.validLayouts 8) :
      DeepEightRawInput r
  | oneBeat {base d} (listed : base ∈ WeakDeletionAddFiveCoreLayout.validLayouts 8)
      (beat : d ∈ beatInsertionDescriptors 12 base) :
      DeepEightRawInput (appendDownUp 12 base d)
  | twoBeats {r first second} (large : 5 ≤ r) (bound : r ≤ 8)
      (beat₁ : first ∈ beatInsertionDescriptors 11 (rowsForSeed 8 r))
      (beat₂ : second ∈ beatInsertionDescriptors 12 (appendDownUp 11 (rowsForSeed 8 r) first)) :
      DeepEightRawInput (appendDownUp 12 (appendDownUp 11 (rowsForSeed 8 r) first) second)

/-- Every actual connected thirteen-point marked \((8,2)\to(8,1)\) realization
has a labelled presentation in one of the three finite source families. -/
theorem arbitrary_marked_deep_eight_normal_form
    (M : MarkedOrder.{0}) [Finite M.Point] (size : Nat.card M.Point = 13)
    (profile : HasAtlasProfile M 8 2 8 1) :
    ∃ rows, DeepEightRawInput rows ∧ ∃ ord : StrictOrder 13 rows,
      ∃ (mark : Fin 13) (label : CategoryOrder ord ≃o M.Point), label mark = M.mark := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  by_cases noSourceBeat : NoBeat M.Point
  · obtain ⟨rows, listed, ord, mark, label, matched⟩ :=
      marked_deep_eight_beat_free_normal_form M size noSourceBeat profile
    exact ⟨rows, .noBeat listed, ord, mark, label, matched⟩
  simp only [NoBeat, not_forall, not_and_or, not_not] at noSourceBeat
  obtain ⟨t, tBeat⟩ := noSourceBeat
  let Q := {p : M.Point // p ≠ t}
  letI : Fintype Q := inferInstanceAs (Fintype {p : M.Point // p ≠ t})
  by_cases noNextBeat : NoBeat Q
  · obtain ⟨base, listed, seed, d, beat, order, mark, label, matched⟩ :=
      marked_deep_eight_one_beat_normal_form M size t tBeat noNextBeat profile
    exact ⟨appendDownUp 12 base d, .oneBeat listed beat, order, mark, label, matched⟩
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
  have family : DeepEightRawInput (appendDownUp 12
      (appendDownUp 11 (rowsForSeed 8 r) undo₁.descriptor) undo₂.descriptor) :=
    .twoBeats atLeastFive high (undo₁.mem_beatInsertionDescriptors uBeat)
      (undo₂.mem_beatInsertionDescriptors tBeat)
  exact ⟨_, family, undo₂.order, undo₂.iso.symm M.mark, undo₂.iso, undo₂.iso.apply_symm_apply M.mark⟩

#print axioms arbitrary_marked_deep_eight_normal_form

end FiniteTopology