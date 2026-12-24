module

public import FiniteTopologyModernTwelveSevenCoreLevels
public import FiniteTopologyModernThirteenDeepSevenSourceGeometryAllSurvivors
public import FiniteTopologyR139MinimalTwoMiddleCategoryFloorShared

@[expose] public section

namespace FiniteTopology.MarkedOrder.DeepSix13NoBeat

open Topology ObstructionStructure

/-- The level restrictions for a thirteen-point deep-six actual weak deletion.
The mark's non-beat weakness forces two middle points. The first subdivision
obstruction forces at least three minimal points. -/
theorem source_levels (M : MarkedOrder.{0}) [Fintype M.Point] [DecidableEq M.Point]
    (size : Nat.card M.Point = 13) (clean : NoBeat M.Point) {b j : Nat}
    (actual : HasAtlasProfile M 6 2 b j) :
    let levels := ((minima M.Point).card, (middle M.Point).card, (maxima M.Point).card)
    levels = (3,2,8) ∨ levels = (3,3,7) ∨ levels = (3,4,6) ∨
      levels = (4,2,7) ∨ levels = (4,3,6) ∨ levels = (5,2,6) := by
  classical
  obtain ⟨_, _, linked, ends⟩ := actual
  obtain ⟨weak, before, _⟩ := ends.holds
  have count : Fintype.card M.Point = 13 := Nat.card_eq_fintype_card.symm.trans size
  letI : Nontrivial M.Point := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have noIso := nontrivial_connected_no_isolated M.mark
    ((orderComponentCount_eq_one_iff_connected M.mark).mp linked)
  have lower := deep_noBeat_minima_ge_three clean noIso (firstCoverDenied_of_stable_depth_two before)
  have upper : 6 ≤ (maxima M.Point).card :=
    Nat.le_of_not_gt (fun small => before.1.2 _ small categoricalCover_by_maximal_downsets)
  have middleBound : 2 ≤ (middle M.Point).card := by
    by_contra! small
    have unique : ∀ x y : M.Point, IsMiddle x → IsMiddle y → x = y :=
      fun x y hx hy => Finset.card_le_one.mp (by omega : (middle M.Point).card ≤ 1)
        x (mem_middle.mpr hx) y (mem_middle.mpr hy)
    exact (weak_is_beat_of_unique_middle unique M.mark weak).elim (clean M.mark).1 (clean M.mark).2
  have total := card_levels_without_isolated noIso
  simp only [Prod.mk.injEq]
  omega

def ShapeFloor (m t k : Nat) : Prop :=
  ∀ (M : MarkedOrder.{0}) [Fintype M.Point] [DecidableEq M.Point] {b j : Nat},
    Nat.card M.Point = 13 → NoBeat M.Point → HasAtlasProfile M 6 2 b j →
    (minima M.Point).card = m → (middle M.Point).card = t → (maxima M.Point).card = k → 4 ≤ b

/-- The tight six-maximum two-middle case follows from the structural
category bound after a weak deletion. -/
theorem target_floor_shape526 : ShapeFloor 5 2 6 := by
  intro M _ _ b j size clean actual minima mids peaks
  have profiles := actual.2.choose_spec.2.holds
  have ordinary : HasOrdinaryCategory (WithLowerSet M.Point) (maxima M.Point).card :=
    peaks.symm ▸ profiles.2.1.1
  rcases R139TwoMiddle.floor_of_two_middle_tight_maxima clean mids.le profiles.1
    ordinary profiles.2.2.1.1 with maximum | minimum
  · omega
  · omega

theorem floor_of_remaining_noBeat_shapes
    (s328 : ShapeFloor 3 2 8) (s337 : ShapeFloor 3 3 7) (s346 : ShapeFloor 3 4 6)
    (s427 : ShapeFloor 4 2 7) (s436 : ShapeFloor 4 3 6)
    (M : MarkedOrder.{0}) [Fintype M.Point] [DecidableEq M.Point] {b j : Nat}
    (size : Nat.card M.Point = 13) (clean : NoBeat M.Point) (actual : HasAtlasProfile M 6 2 b j) : 4 ≤ b := by
  have split := source_levels M size clean actual
  simp only [Prod.mk.injEq] at split
  rcases split with h | h | h | h | h | h
  · exact s328 M size clean actual h.1 h.2.1 h.2.2
  · exact s337 M size clean actual h.1 h.2.1 h.2.2
  · exact s346 M size clean actual h.1 h.2.1 h.2.2
  · exact s427 M size clean actual h.1 h.2.1 h.2.2
  · exact s436 M size clean actual h.1 h.2.1 h.2.2
  · exact target_floor_shape526 M size clean actual h.1 h.2.1 h.2.2

#print axioms source_levels
#print axioms target_floor_shape526
#print axioms floor_of_remaining_noBeat_shapes

end FiniteTopology.MarkedOrder.DeepSix13NoBeat
