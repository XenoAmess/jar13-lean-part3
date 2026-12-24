module

public import FiniteTopologyDeepEightBeatFreeNormalForm
public import FiniteTopologyDeepEightOneBeatLayout
public import FiniteTopologyBeatDescriptorEnumeration

@[expose] public section

namespace FiniteTopology

open Topology ObstructionStructure MarkedOrder

private theorem at_most_one_middle_downbeat_of_height_one_deletion {P : Type*} [PartialOrder P]
    {t : P} (height : HeightLEOne {z : P // z ≠ t}) (beat : DownBeat t) :
    ∀ a b : P, IsMiddle a → IsMiddle b → a = b := by
  classical
  obtain ⟨w, wt, greatest⟩ := beat
  have oldMid {z : P} (survives : z ≠ t) (middle : IsMiddle z) : z = w := by
    by_contra different
    obtain ⟨lo, below⟩ := not_isMin_iff.mp middle.1
    obtain ⟨hi, above⟩ := not_isMax_iff.mp middle.2
    have oldLower : ∃ a : P, a ≠ t ∧ a < z := by
      by_cases same : lo = t
      · exact ⟨w, wt.ne, wt.trans (same ▸ below)⟩
      · exact ⟨lo, same, below⟩
    have oldUpper : ∃ b : P, b ≠ t ∧ z < b := by
      by_cases same : hi = t
      · exact ⟨w, wt.ne, lt_of_le_of_ne (greatest z (same ▸ above)) different⟩
      · exact ⟨hi, same, above⟩
    obtain ⟨a, na, az⟩ := oldLower
    obtain ⟨b, nb, zb⟩ := oldUpper
    exact height (show (⟨a,na⟩ : {x : P // x ≠ t}) < ⟨z,survives⟩ from az)
      (show (⟨z,survives⟩ : {x : P // x ≠ t}) < ⟨b,nb⟩ from zb)
  have exclusive (tm : IsMiddle t) (wm : IsMiddle w) : False := by
    obtain ⟨a, aw⟩ := not_isMin_iff.mp wm.1
    obtain ⟨b, tb⟩ := not_isMax_iff.mp tm.2
    have na : a ≠ t := (aw.trans wt).ne
    have nb : b ≠ t := tb.ne.symm
    exact height (show (⟨a,na⟩ : {x : P // x ≠ t}) < ⟨w,wt.ne⟩ from aw)
      (show (⟨w,wt.ne⟩ : {x : P // x ≠ t}) < ⟨b,nb⟩ from wt.trans tb)
  intro a b ma mb
  by_cases aAt : a = t <;> by_cases bAt : b = t
  · exact aAt.trans bAt.symm
  · exact (exclusive (aAt ▸ ma) (oldMid bAt mb ▸ mb)).elim
  · exact (exclusive (bAt ▸ mb) (oldMid aAt ma ▸ ma)).elim
  · exact (oldMid aAt ma).trans (oldMid bAt mb).symm

/-- Inserting a single ordinary beat point into a height-one order
can create at most one middle point. -/
theorem at_most_one_middle_beat_of_height_one_deletion {P : Type*} [PartialOrder P]
    {t : P} (height : HeightLEOne {z : P // z ≠ t}) (beat : UpBeat t ∨ DownBeat t) :
    ∀ a b : P, IsMiddle a → IsMiddle b → a = b := by
  rcases beat with up | down
  · let Q := {z : Pᵒᵈ // z ≠ OrderDual.toDual t}
    have dualHeight : HeightLEOne Q := by
      intro a b c ab bc
      exact height (show (⟨c.val,c.property⟩ : {x : P // x ≠ t}) < ⟨b.val,b.property⟩ from bc)
        (show (⟨b.val,b.property⟩ : {x : P // x ≠ t}) < ⟨a.val,a.property⟩ from ab)
    intro a b ma mb
    exact at_most_one_middle_downbeat_of_height_one_deletion dualHeight up
      (OrderDual.toDual a) (OrderDual.toDual b) ma.symm mb.symm
  · exact at_most_one_middle_downbeat_of_height_one_deletion height down

theorem actual_deep_eight_mark_is_not_beat (M : MarkedOrder.{0}) [Finite M.Point]
    (profile : HasAtlasProfile M 8 2 8 1) :
    ¬ (UpBeat M.mark ∨ DownBeat M.mark) := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  obtain ⟨_, _, _, ends⟩ := profile
  obtain ⟨_, before, after⟩ := ends.holds
  intro isBeat
  have carried := (orderCategoryDepthAt_iff_of_beatDeletion isBeat).mp before
  obtain ⟨_, _, stable, depth⟩ := carried
  obtain ⟨_, _, other, actual⟩ := after
  have same : leastStableSubdivisionDepth stable = leastStableSubdivisionDepth other := rfl
  omega

theorem deleteNatCard_add_one {P : Type*} [Finite P] (t : P) :
    Nat.card {z : P // z ≠ t} + 1 = Nat.card P := by
  classical
  letI : Fintype P := Fintype.ofFinite P
  let e : ({z : P // z = t} ⊕ {z : P // z ≠ t}) ≃ P := Equiv.sumCompl (fun z => z = t)
  have count := Nat.card_congr e
  have single : Nat.card {z : P // z = t} = 1 := by
    letI : Unique {z : P // z = t} := ⟨⟨⟨t,rfl⟩⟩, fun z => Subtype.ext z.property⟩
    exact Nat.card_unique
  rw [Nat.card_sum, single] at count
  omega

/-- A marked source with a twelve-point ordinary core is an actual
one-beat insertion into a witnessed four-lower-point layout. -/
theorem marked_deep_eight_one_beat_normal_form
    (M : MarkedOrder.{0}) [Finite M.Point] (size : Nat.card M.Point = 13)
    (t : M.Point) (beat : UpBeat t ∨ DownBeat t) (core : NoBeat {p : M.Point // p ≠ t})
    (profile : HasAtlasProfile M 8 2 8 1) :
    ∃ base ∈ WeakDeletionAddFiveCoreLayout.validLayouts 8, ∃ seed : StrictOrder 12 base,
      ∃ d ∈ beatInsertionDescriptors 12 base,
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
  exact ⟨rows, present, seed, pinned.descriptor, emitted, pinned.order, pinned.iso.symm M.mark,
    pinned.iso, pinned.iso.apply_symm_apply M.mark⟩

#print axioms at_most_one_middle_beat_of_height_one_deletion
#print axioms actual_deep_eight_mark_is_not_beat
#print axioms marked_deep_eight_one_beat_normal_form

end FiniteTopology