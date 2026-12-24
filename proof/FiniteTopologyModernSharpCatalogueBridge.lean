module

public import FiniteTopologyModernTwelveShallowEightExact

public section

set_option linter.style.haveILetI false

/-! The union of all strict ordinary drops from ordinary category eight at twelve points. -/
namespace FiniteTopology.MarkedOrder.ShallowEight

open Topology

/-- The two-block rigidity model bounds the source ordinary category by twice the target
ordinary category minus one. -/
theorem strict_drop_band {P : Type*} [PartialOrder P] [Finite P] {x : P}
    (point : IsWeakPoint x) (connected : ∀ y, (comparabilitySetoid P).r y x)
    {a b : Nat} (many : 2 ≤ a) (drop : b < a)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet {y : P // y ≠ x}) b)
    (size : Nat.card P ≤ a + 4) : a ≤ 2 * b - 1 := by
  classical
  obtain ⟨sizes, _, iso, mark⟩ :=
    strict_weakDeletion_add_four_is_marked_twoBlock point x connected many drop before after size
  have sourceCount : a = sizes 0 + sizes 1 + 1 := by
    simpa only [WeakTwoIncidenceBlock.apexCount, Fin.sum_univ_two] using
      before.unique ((WeakTwoIncidenceBlock.source_ordinary sizes).of_homeomorph
        (lowerSetHomeomorph iso.symm))
  let survivor : WeakTwoIncidenceBlock.Target sizes ≃o {y : P // y ≠ x} :=
    ⟨iso.toEquiv.subtypeEquiv (fun y => by
      rw [← mark]
      exact (iso.injective.eq_iff).not.symm), fun {_ _} => iso.le_iff_le⟩
  have targetCount (i : Fin 2) (largest : ∀ j, sizes j ≤ sizes i) : b = sizes i + 1 :=
    after.unique ((WeakTwoIncidenceBlock.target_ordinary sizes i rfl largest).of_homeomorph
      (lowerSetHomeomorph survivor.symm))
  rcases le_total (sizes 0) (sizes 1) with le | le
  · have count := targetCount 1 (by intro j; fin_cases j; exacts [le, le_rfl])
    omega
  · have count := targetCount 0 (by intro j; fin_cases j; exacts [le_rfl, le])
    omega

theorem actual_coordinates_unique (M : MarkedOrder.{0}) {a i b j c k d l : Nat}
    (one : HasAtlasProfile M a i b j) (other : HasAtlasProfile M c k d l) :
    a = c ∧ i = k ∧ b = d ∧ j = l := by
  classical
  obtain ⟨_, finite, _, ends⟩ := one
  letI : Finite M.Point := finite
  letI : Fintype M.Point := Fintype.ofFinite _
  obtain ⟨_, first, last⟩ := ends.holds
  obtain ⟨_, _, _, otherEnds⟩ := other
  obtain ⟨_, first', last'⟩ := otherEnds.holds
  exact ⟨first.1.unique first'.1, first.2.2.2.symm.trans first'.2.2.2,
    last.1.unique last'.1, last.2.2.2.symm.trans last'.2.2.2⟩

/-- Every actual strict drop at the stated budget is represented by exactly one explicit
marked row, with both depths determined by the model. -/
theorem exact_strict_ordinary_eight (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 12) {i b j : Nat} (drop : b < 8) :
    HasAtlasProfile M 8 i b j ↔
      ∃! slot : Fin 3, b = slot.val + 5 ∧ i = 1 ∧ j = 1 ∧
        ∃ iso : CategoryOrder (order slot) ≃o M.Point, iso (Fin.last 11) = M.mark := by
  constructor
  · intro actual
    classical
    letI : Fintype M.Point := Fintype.ofFinite _
    have original := actual
    obtain ⟨_, _, connected, profiles⟩ := actual
    obtain ⟨weak, before, after⟩ := profiles.holds
    have reaches := (orderComponentCount_eq_one_iff_connected M.mark).mp connected
    have band := strict_drop_band weak reaches (by decide) drop before.1 after.1 (by omega)
    let slot : Fin 3 := ⟨b - 5, by omega⟩
    have value : b = slot.val + 5 := by change b = b - 5 + 5; omega
    have target : HasOrdinaryCategory (WithLowerSet {z : M.Point // z ≠ M.mark})
        (slot.val + 5) := by simpa only [← value] using after.1
    obtain ⟨iso, pin⟩ := strict_weakDeletion_add_four_marked_orderIso_canonical
      weak M.mark reaches (by decide) (by omega) before.1 target (by omega)
    let label := (labeling slot).symm.trans iso
    have matched : label (Fin.last 11) = M.mark := by
      change iso ((labeling slot).symm (Fin.last 11)) = M.mark
      rw [← labeling_mark slot, (labeling slot).symm_apply_apply, pin]
    have model := (exact_twelve slot M size).mpr ⟨label, matched⟩
    have ⟨_, beforeDepth, _, afterDepth⟩ := actual_coordinates_unique M original model
    refine ⟨slot, ⟨value, beforeDepth, afterDepth, label, matched⟩, ?_⟩
    intro other same
    apply Fin.ext
    omega
  · rintro ⟨slot, ⟨value, beforeDepth, afterDepth, iso, pin⟩, _⟩
    rw [value, beforeDepth, afterDepth]
    exact (exact_twelve slot M size).mpr ⟨iso, pin⟩

#print axioms strict_drop_band
#print axioms actual_coordinates_unique
#print axioms exact_strict_ordinary_eight

end FiniteTopology.MarkedOrder.ShallowEight