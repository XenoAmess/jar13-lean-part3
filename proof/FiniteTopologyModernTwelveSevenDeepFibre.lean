module

public import FiniteTopologyModernDeepMarkedSource
public import FiniteTopologyModernDeepOrdinaryCore
public import FiniteTopologyModernTwelveHighOrdinaryExact

public section

set_option linter.style.haveILetI false

/-! Structural bounds for the entire actual twelve-point source-depth-two ordinary-seven fibre. -/
namespace FiniteTopology.MarkedOrder

open Topology

/-- The ordinary beat core of a deep ordinary-seven source at twelve points has ten,
eleven, or twelve vertices. Its ten-point case has the sharp three-minimum normal form. -/
theorem twelve_seven_two_ordinary_core (M : MarkedOrder.{0}) [Fintype M.Point] [DecidableEq M.Point]
    (size : Nat.card M.Point = 12) {b j : Nat} (actual : HasAtlasProfile M 7 2 b j) :
    ∃ t : Finset M.Point, NoBeat t ∧ OrdinaryBeatPath (Finset.univ : Finset M.Point) t ∧
      orderComponentCount t = 1 ∧ OrderCategoryDepthAt t 2 2 7 2 ∧
      (Fintype.card t = 10 ∨ Fintype.card t = 11 ∨ Fintype.card t = 12) ∧
      (Fintype.card t = 10 → ∃ r : Nat, 2 ≤ r ∧ r ≤ 7 ∧
        Nonempty (↥t ≃o DepthTwoExtremalOrder 7 r)) := by
  obtain ⟨_, _, connected, ends⟩ := actual
  obtain ⟨_, before, _⟩ := ends.holds
  obtain ⟨t, core, path, connectedCore, profileCore, lower, upper, sharp⟩ :=
    deep_ordinary_beat_core_at_least_add_three (by decide) (by decide) connected before
  rw [Nat.card_eq_fintype_card] at size
  exact ⟨t, core, path, connectedCore, profileCore, by omega, sharp⟩

/-- A surviving ordinary-eight target at this point count must have depth one;
larger ordinary categories are impossible. -/
theorem twelve_seven_two_target_upper (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 12) {b j : Nat} (actual : HasAtlasProfile M 7 2 b j) :
    2 ≤ b ∧ b ≤ 8 ∧ (b = 8 → j = 1) ∧ (j = 0 ↔ b = 2) := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  have nonbeat := actual.mark_nonbeat M
  obtain ⟨_, _, connected, ends⟩ := actual
  obtain ⟨point, _, after⟩ := ends.holds
  let Q := {y : M.Point // y ≠ M.mark}
  have survivorCard : Nat.card Q = 11 := by
    have count : Nat.card Q + 1 = Nat.card M.Point := by
      letI : Nonempty M.Point := ⟨M.mark⟩
      simp only [Q, Nat.card_eq_fintype_card, ne_eq, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq]
      exact Nat.sub_add_cancel (Fintype.card_pos (α := M.Point))
    omega
  have floor : 2 ≤ b := by
    by_contra! small
    exact after.2.1.2 b small (after.1.1.orderRealization_of_iteratedSubdivision (P := Q) (k := 0))
  have reaches := (orderComponentCount_eq_one_iff_connected M.mark).mp connected
  obtain ⟨q, survivorPaths⟩ := weakPoint_delete_connected point reaches
  have minimum := connected_ordinary_add_two_le_card Q q survivorPaths floor after.1
  have bound : b ≤ 8 := by
    by_contra! high
    have nine : b = 9 := by omega
    obtain ⟨label⟩ := connected_ordinary_minimum_isomorphic Q q survivorPaths floor (by omega) after.1
    exact nonbeat (weakPoint_isBeat_of_delete_bipartiteTwoOrder floor label point)
  have positive : j = 0 ↔ b = 2 := after.2.2.2 ▸
    leastStableSubdivisionDepth_eq_zero_iff after.2.2.1 after.1
  refine ⟨floor, bound, fun eight => ?_, positive⟩
  by_contra wrong
  have depth : 2 ≤ j := by
    have nonzero := fun h : j = 0 => (show b ≠ 2 by omega) (positive.mp h)
    omega
  have endpoint : OrderCategoryDepthAt Q 2 2 8 j := by simpa only [← eight] using after
  exact nonbeat (ShallowEight.weak_insertion_over_eleven_point_deep_eight_is_beat
    point M.mark reaches size depth endpoint)

#print axioms twelve_seven_two_ordinary_core
#print axioms twelve_seven_two_target_upper

end FiniteTopology.MarkedOrder