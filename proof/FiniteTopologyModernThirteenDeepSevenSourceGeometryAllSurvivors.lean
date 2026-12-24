module

public import FiniteTopologyModernTwelveSevenCoreLevels
public import FiniteTopologyModernDeepMarkedSource
public import FiniteTopologyDeepEightOneBeatNormalForm

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSourceGeometry

open Topology ObstructionStructure

set_option linter.style.haveILetI false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem ordinary_core_range (M : MarkedOrder.{0}) [Fintype M.Point] [DecidableEq M.Point]
    (size : Fintype.card M.Point = 13) {b j : Nat} (actual : HasAtlasProfile M 7 2 b j) :
    ∃ t : Finset M.Point, NoBeat t ∧ OrdinaryBeatPath (Finset.univ : Finset M.Point) t ∧
      orderComponentCount t = 1 ∧ OrderCategoryDepthAt t 2 2 7 2 ∧
      10 ≤ Fintype.card t ∧ Fintype.card t ≤ 13 ∧
      (Fintype.card t = 10 → ∃ r : Nat, 2 ≤ r ∧ r ≤ 7 ∧ Nonempty (↥t ≃o DepthTwoExtremalOrder 7 r)) := by
  obtain ⟨_, _, linked, ends⟩ := actual
  obtain ⟨_, before, _⟩ := ends.holds
  obtain ⟨t, core, path, conn, prof, low, large, sharp⟩ :=
    deep_ordinary_beat_core_at_least_add_three (by decide : 2 ≤ 7) (by decide : 2 ≤ 2) linked before
  exact ⟨t, core, path, conn, prof, low, large.trans_eq size, sharp⟩

theorem beat_free_source_levels (M : MarkedOrder.{0}) [Fintype M.Point] [DecidableEq M.Point]
    (size : Fintype.card M.Point = 13) (core : NoBeat M.Point) {b j : Nat} (actual : HasAtlasProfile M 7 2 b j) :
    let levels := ((minima M.Point).card,(maxima M.Point).card,(middle M.Point).card)
    levels = (3,7,3) ∨ levels = (3,8,2) ∨ levels = (4,7,2) := by
  classical
  have notBeat := actual.mark_nonbeat M
  obtain ⟨_, _, linked, ends⟩ := actual
  obtain ⟨weak, before, _⟩ := ends.holds
  have middleBound : 2 ≤ (middle M.Point).card := by
    by_contra! small
    have unique : ∀ x y : M.Point, IsMiddle x → IsMiddle y → x = y :=
      fun x y hx hy => Finset.card_le_one.mp (by omega : (middle M.Point).card ≤ 1)
        x (mem_middle.mpr hx) y (mem_middle.mpr hy)
    exact notBeat (weak_is_beat_of_unique_middle unique M.mark weak)
  obtain ⟨low, high, total⟩ := deep_seven_ordinary_core_levels core linked before
  simp only [Prod.mk.injEq]
  omega

theorem one_beat_core_levels (M : MarkedOrder.{0}) [Fintype M.Point] [DecidableEq M.Point]
    (size : Fintype.card M.Point = 13) {b j : Nat} (actual : HasAtlasProfile M 7 2 b j)
    (point : M.Point) (beat : UpBeat point ∨ DownBeat point)
    (core : NoBeat {p : M.Point // p ≠ point}) :
    let Q := {p : M.Point // p ≠ point}
    let levels := ((minima Q).card, (maxima Q).card, (middle Q).card)
    levels = (3,7,2) ∨ levels = (3,8,1) ∨ levels = (4,7,1) := by
  classical
  let Q := {p : M.Point // p ≠ point}
  have count : Fintype.card Q = 12 := by
    have erased := deleteNatCard_add_one point
    simp only [Nat.card_eq_fintype_card] at erased
    change Fintype.card Q + 1 = Fintype.card M.Point at erased
    omega
  have notBeat := actual.mark_nonbeat M
  obtain ⟨_, _, linked, endpoints⟩ := actual
  obtain ⟨weak, source, _⟩ := endpoints.holds
  have profile : OrderCategoryDepthAt Q 2 2 7 2 := (orderCategoryDepthAt_iff_of_beatDeletion beat).mp source
  have linkedQ : orderComponentCount Q = 1 := (orderComponentCount_beatFold beat).symm.trans linked
  have hasMiddle : 1 ≤ (middle Q).card := by
    by_contra! tooSmall
    have height : HeightLEOne Q := by
      intro x y z xy yz
      have mid : y ∈ middle Q := mem_middle.mpr ⟨fun low => low.not_lt xy, fun high => high.not_lt yz⟩
      have none : (middle Q).card = 0 := by omega
      exact (Finset.notMem_empty y) (Finset.card_eq_zero.mp none ▸ mid)
    have unique := at_most_one_middle_beat_of_height_one_deletion height beat
    exact notBeat (weak_is_beat_of_unique_middle unique M.mark weak)
  obtain ⟨minBound, maxBound, total⟩ := deep_seven_ordinary_core_levels core linkedQ profile
  have tally := total.trans count
  change 3 ≤ (minima Q).card at minBound
  change 7 ≤ (maxima Q).card at maxBound
  change (minima Q).card + (maxima Q).card + (middle Q).card = 12 at tally
  change ((minima Q).card, (maxima Q).card, (middle Q).card) = (3,7,2) ∨
    ((minima Q).card, (maxima Q).card, (middle Q).card) = (3,8,1) ∨
    ((minima Q).card, (maxima Q).card, (middle Q).card) = (4,7,1)
  simp only [Prod.mk.injEq]
  omega

theorem irreducible_beat_dominator_eq_mark (M : MarkedOrder.{0})
    {b j : Nat} (actual : HasAtlasProfile M 7 2 b j) (irred : NoSameColorBeat (fun p : M.Point => p = M.mark))
    {p d : M.Point} (beat : BeatDominatedBy p d) : d = M.mark := by
  classical
  have off : p ≠ M.mark := fun found => actual.mark_nonbeat M (found ▸ beat.isBeat)
  by_contra elsewhere
  exact (noSameColorBeat_mark_iff M.mark).mp irred p d off elsewhere beat

#print axioms ordinary_core_range
#print axioms beat_free_source_levels
#print axioms one_beat_core_levels
#print axioms irreducible_beat_dominator_eq_mark

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSourceGeometry

