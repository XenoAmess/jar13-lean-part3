module

public import FiniteTopologyR865OriginalThreeMinimaCoreSupport
public import FiniteTopologyLSWeakDeletionLevelLayouts
public meta import Batteries.Tactic.OpenPrivate
import all FiniteTopologyModernSharpDropProof
import all FiniteTopologyR865OriginalThreeMinimaCoreSupport

@[expose] public section

namespace FiniteTopology
open Topology ObstructionStructure
open private not_isolated_of_connected minima_card_ge_two card_three_of_mem_distinct
  ObstructionStructure.level_card_sum from FiniteTopologyModernSharpDropProof
open private common_minima_of_two_minima from FiniteTopologyR865OriginalThreeMinimaCoreSupport
universe u


section TwoMinima
variable {P : Type u} [PartialOrder P] [Fintype P]

private theorem all_minima_lt_of_noBeat_two_minima
    (core : NoBeat P) (two : (minima P).card = 2)
    {p y : P} (minimal : IsMin p) (notMin : ¬ IsMin y) : p < y := by
  classical
  by_contra outside
  obtain ⟨i, j, different, im, jm, iy, jy⟩ := exists_two_minima_below core notMin
  have three := card_three_of_mem_distinct (mem_minima.mpr minimal)
    (mem_minima.mpr im) (mem_minima.mpr jm)
    (fun eq => outside (eq ▸ iy)) (fun eq => outside (eq ▸ jy)) different
  omega

theorem noBeat_two_minima_not_one_middle
    (core : NoBeat P) (two : (minima P).card = 2) : (middle P).card ≠ 1 := by
  classical
  intro singleton
  obtain ⟨v, inMiddle⟩ := Finset.card_pos.mp (show 0 < (middle P).card by omega)
  have vMid := mem_middle.mp inMiddle
  obtain ⟨y, vy⟩ := not_isMax_iff.mp vMid.2
  obtain ⟨w, wy, wv⟩ : ∃ w : P, w < y ∧ ¬ w ≤ v := by
    by_contra! h
    exact (core y).2 ⟨v,vy,h⟩
  have wMid : IsMiddle w :=
    ⟨fun minimal => wv (all_minima_lt_of_noBeat_two_minima core two minimal vMid.1).le,
      fun maximal => maximal.not_lt wy⟩
  exact wv ((Finset.card_le_one.mp (by omega : (middle P).card ≤ 1)
    w (mem_middle.mpr wMid) v inMiddle).le)
end TwoMinima

private theorem heightLEOne_of_middle_eq_empty {P : Type u} [PartialOrder P] [Fintype P]
    (none : middle P = ∅) : HeightLEOne P := by
  intro x y z xy yz
  have witness := mem_middle.mpr ⟨fun h => h.not_lt xy, fun h => h.not_lt yz⟩
  simp [none] at witness

def OrdinaryAddFourLayout (a m t k : Nat) : Prop :=
  (m = 2 ∧ t = 2 ∧ k = a) ∨ (m = 3 ∧ t = 0 ∧ k = a+1) ∨
  (m = 3 ∧ t = 1 ∧ k = a) ∨ (m = 4 ∧ t = 0 ∧ k = a)

theorem noBeat_connected_ordinary_add_four_shapes {P : Type u} [PartialOrder P] [Fintype P]
    (base : P) (connected : ∀ x, (comparabilitySetoid P).r x base)
    (core : NoBeat P) {a : Nat} (two : 2 ≤ a)
    (ordinary : HasOrdinaryCategory (WithLowerSet P) a) (size : Nat.card P = a+4) :
    OrdinaryAddFourLayout a (minima P).card (middle P).card (maxima P).card := by
  classical
  haveI : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have noIso := not_isolated_of_connected base connected
  have minGe := minima_card_ge_two core noIso
  have maxGe : a ≤ (maxima P).card := Nat.le_of_not_gt fun small =>
    ordinary.2 _ small (hasCategoricalOpenCover_maxima P)
  have level := ObstructionStructure.level_card_sum noIso
  rw [← Nat.card_eq_fintype_card, size] at level
  unfold OrdinaryAddFourLayout
  by_cases minTwo : (minima P).card = 2
  · have notOne := noBeat_two_minima_not_one_middle core minTwo
    have notZero : (middle P).card ≠ 0 := by
      intro zero
      have none := Finset.card_eq_zero.mp zero
      have eqMax := ordinaryCategory_eq_maxima_of_common_lower_pairs P
        (heightLEOne_of_middle_eq_empty none)
        (fun a b ma mb _ => common_minima_of_two_minima core minTwo
          (fun h => noIso a ⟨h, ma⟩) (fun h => noIso b ⟨h, mb⟩))
      have equal := ordinary.unique eqMax
      omega
    omega
  · omega

/-- Every such core admits an encoding in a degree-sorted level layout. -/
theorem noBeat_connected_ordinary_add_four_layouts {P : Type u} [PartialOrder P] [Fintype P]
    (base : P) (connected : ∀ x, (comparabilitySetoid P).r x base)
    (core : NoBeat P) {a : Nat} (two : 2 ≤ a)
    (ordinary : HasOrdinaryCategory (WithLowerSet P) a) (size : Nat.card P = a+4) :
    ∃ m t k : Nat, OrdinaryAddFourLayout a m t k ∧
      ∃ rows ∈ WeakDeletionLevelLayouts.layouts m t k,
        WeakDeletionLevelLayouts.minimaDegreeSorted (m+t+k) m rows = true ∧
        ∃ ord : StrictOrder (m+t+k) rows, Nonempty (CategoryOrder ord ≃o P) := by
  classical
  haveI : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨rows, member, sorted, ord, iso⟩ := WeakDeletionLevelLayouts.covers_of_levels_sorted_minima
    core (not_isolated_of_connected base connected) rfl rfl rfl
  exact ⟨_, _, _, noBeat_connected_ordinary_add_four_shapes base connected core two ordinary size,
    rows, member, sorted, ord, iso⟩

#print axioms noBeat_connected_ordinary_add_four_shapes
#print axioms noBeat_connected_ordinary_add_four_layouts

end FiniteTopology