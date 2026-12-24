module

public import FiniteTopologyDeepEightArbitrarySourceForms

@[expose] public section

namespace FiniteTopology.MarkedOrder

open Topology ObstructionStructure

/-- The first ordinary-core size compatible with this marked endpoint is
thirteen, so a twelve-point predecessor cannot realize it. -/
theorem no_twelve_point_deep_eight_to_shallow_eight
    (M : MarkedOrder.{0}) [Finite M.Point] (size : Nat.card M.Point = 12) :
    ¬ HasAtlasProfile M 8 2 8 1 := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  letI : Nonempty M.Point := ⟨M.mark⟩
  letI : Nontrivial M.Point := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  intro profile
  have notBeatMark := actual_deep_eight_mark_is_not_beat M profile
  obtain ⟨_, _, conn, endpoints⟩ := profile
  obtain ⟨weak, source, _⟩ := endpoints.holds
  by_cases core : NoBeat M.Point
  · have noIso := nontrivial_connected_no_isolated M.mark
      ((orderComponentCount_eq_one_iff_connected M.mark).mp conn)
    have minCount := deep_noBeat_minima_ge_three core noIso (firstCoverDenied_of_stable_depth_two source)
    have maxCount : 8 ≤ (maxima M.Point).card :=
      Nat.le_of_not_gt (fun small => source.1.2 _ small categoricalCover_by_maximal_downsets)
    have midCount : 2 ≤ (middle M.Point).card := by
      by_contra! small
      have unique : ∀ a b : M.Point, IsMiddle a → IsMiddle b → a = b :=
        fun a b ha hb => Finset.card_le_one.mp (by omega : (middle M.Point).card ≤ 1)
          a (mem_middle.mpr ha) b (mem_middle.mpr hb)
      exact notBeatMark (weak_is_beat_of_unique_middle unique M.mark weak)
    have counts := card_levels_without_isolated noIso
    rw [← Nat.card_eq_fintype_card, size] at counts
    omega
  simp only [NoBeat, not_forall, not_and_or, not_not] at core
  obtain ⟨t, beat⟩ := core
  let Q := {p : M.Point // p ≠ t}
  letI : Fintype Q := inferInstanceAs (Fintype {p : M.Point // p ≠ t})
  have sizeQ : Nat.card Q = 11 := by
    have count := deleteNatCard_add_one t
    change Nat.card Q + 1 = Nat.card M.Point at count
    omega
  have connected : orderComponentCount Q = 1 := (orderComponentCount_beatFold beat).symm.trans conn
  have after : OrderCategoryDepthAt Q 2 2 8 2 := (orderCategoryDepthAt_iff_of_beatDeletion beat).mp source
  have noBeatQ : NoBeat Q := by
    by_contra h
    simp only [NoBeat, not_forall, not_and_or, not_not] at h
    obtain ⟨u, further⟩ := h
    have linked := (orderComponentCount_beatFold further).symm.trans connected
    have after₂ := (orderCategoryDepthAt_iff_of_beatDeletion further).mp after
    have floor := deep_ordinary_eight_size_floor linked after₂
    have counted := deleteNatCard_add_one u
    rw [Nat.card_eq_fintype_card] at counted
    omega
  letI : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨base⟩ : Nonempty Q := inferInstance
  haveI : Nonempty Q := ⟨base⟩
  have noIso := nontrivial_connected_no_isolated base
    ((orderComponentCount_eq_one_iff_connected base).mp connected)
  have maxs : 8 ≤ (maxima Q).card :=
    Nat.le_of_not_gt (fun small => after.1.2 _ small categoricalCover_by_maximal_downsets)
  have tight : Fintype.card Q ≤ 11 := (Nat.card_eq_fintype_card.symm.trans sizeQ).le
  obtain ⟨_, _, _, height⟩ := eleven_point_deep_eight_core_levels noBeatQ noIso maxs
    (firstCoverDenied_of_stable_depth_two after) tight
  have unique := at_most_one_middle_beat_of_height_one_deletion height beat
  exact notBeatMark (weak_is_beat_of_unique_middle unique M.mark weak)

/-- No ordinary beat can be folded to a vertex other than the mark
in an actual size-thirteen realization of this endpoint. -/
theorem deep_eight_marked_irreducible_436
    (M : MarkedOrder.{0}) [Finite M.Point] (size : Nat.card M.Point = 13)
    (profile : HasAtlasProfile M 8 2 8 1) : NoSameColorBeat (fun x : M.Point => x = M.mark) :=
  atlas_irreducible_of_missing_predecessor no_twelve_point_deep_eight_to_shallow_eight M size profile

theorem deep_eight_ordinary_beat_dominator_eq_mark
    (M : MarkedOrder.{0}) [Finite M.Point] (size : Nat.card M.Point = 13)
    (profile : HasAtlasProfile M 8 2 8 1)
    {y d : M.Point} (beat : BeatDominatedBy y d) : d = M.mark := by
  by_contra other
  have away : y ≠ M.mark := fun same =>
    actual_deep_eight_mark_is_not_beat M profile (same ▸ beat.isBeat)
  exact (noSameColorBeat_mark_iff M.mark).mp (deep_eight_marked_irreducible_436 M size profile)
    y d away other beat

#print axioms no_twelve_point_deep_eight_to_shallow_eight
#print axioms deep_eight_marked_irreducible_436
#print axioms deep_eight_ordinary_beat_dominator_eq_mark

end FiniteTopology.MarkedOrder