module

public import FiniteTopologyR865DeepSixRepeatedMiddleTightCaps
public import FiniteTopologyR865DeepSixRepeatedMiddleFourGoodRetract
public import FiniteTopologyR865DeepSixOriginalMaximaAboveBound
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.Layout

open Topology ObstructionStructure

set_option maxRecDepth 24000
set_option maxHeartbeats 2300000

variable {P : Type*} [PartialOrder P] [Fintype P]

theorem middle_not_weak {t k : Nat} (g : Layout P t k) (clean : NoBeat P) (j : Fin t) :
    ¬ IsWeakPoint (g.mid j) := by
  intro weak
  rcases weak with lower | upper
  · apply (clean (g.mid j)).2
    apply downBeat_of_contractible_antichain_link _ _ lower
    intro a b ab
    change a.val ≤ b.val at ab
    apply Subtype.ext
    rcases (g.below_mid j b.val).mp b.property with left | right
    · change b.val = g.low 0 at left
      rw [left] at ab ⊢
      exact ab.antisymm (g.low_isMin 0 ab)
    · change b.val = g.low 1 at right
      rw [right] at ab ⊢
      exact ab.antisymm (g.low_isMin 1 ab)
  · apply (clean (g.mid j)).1
    apply upBeat_of_contractible_antichain_link _ _ upper
    intro a b ab
    obtain ⟨k, peak⟩ := g.above_mid_is_peak a.property
    apply Subtype.ext
    change a.val ≤ b.val at ab
    rw [peak] at ab ⊢
    exact ab.antisymm (g.peak_isMax k ab)

theorem outside_minimum_not_weak {t k : Nat} (g : Layout P t k) (clean : NoBeat P) :
    ¬ IsWeakPoint (g.low 2) := by
  intro weak
  rcases weak with lower | upper
  · obtain ⟨w, _⟩ := (contractible_iff_id_nullhomotopic _).mp lower
    exact w.ofUpperSet.property.not_ge (g.low_isMin 2 w.ofUpperSet.property.le)
  · apply (clean (g.low 2)).1
    apply upBeat_of_contractible_antichain_link _ _ upper
    intro a b ab
    rcases g.above_corner_is_mid_or_peak a.property with ⟨k,mid⟩ | ⟨k,peak⟩
    · have h : g.low 2 < g.mid k := mid ▸ a.property
      rcases (g.below_mid k _).mp h with low0 | low1
      · exact ((by decide : (2 : Fin 3) ≠ 0) (g.low_injective low0)).elim
      · exact ((by decide : (2 : Fin 3) ≠ 1) (g.low_injective low1)).elim
    · apply Subtype.ext
      change a.val ≤ b.val at ab
      rw [peak] at ab ⊢
      exact ab.antisymm (g.peak_isMax k ab)

theorem lower_contractible_forbids_min {t k : Nat} (g : Layout P t k) (i : Fin 3)
    (lower : ContractibleSpace (WithUpperSet {y : P // y < g.low i})) : False := by
  obtain ⟨w, _⟩ := (contractible_iff_id_nullhomotopic _).mp lower
  exact w.ofUpperSet.property.not_ge (g.low_isMin i w.ofUpperSet.property.le)

theorem repeated_middle_target_floor (g : Layout P 4 6) (clean : NoBeat P)
    (connected : ∀ x y, (comparabilitySetoid P).r x y)
    (maxCount : (maxima P).card = 6)
    (before : HasOrdinaryCategory (WithLowerSet P) 6)
    (mark : P) (weak : IsWeakPoint mark) {b : Nat}
    (after : HasCategoricalOpenCover (WithLowerSet {p : P // p ≠ mark}) b) :
    4 ≤ b := by
  rcases g.roles mark with ⟨i,rfl⟩ | ⟨j,rfl⟩ | ⟨a,rfl⟩
  · have corner : i = 0 ∨ i = 1 := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (g.outside_minimum_not_weak clean weak).elim
    have upper : ContractibleSpace (WithUpperSet (g.UpperOfCorner i)) := by
      rcases weak with lower | upper
      · exact (g.lower_contractible_forbids_min i lower).elim
      · exact upper
    let four : Fin 4 ↪ Fin 6 := ⟨fun a => a.castLE (by decide), fun _ _ eq =>
      Fin.ext (congrArg (fun z : Fin 6 => z.val) eq)⟩
    rcases corner with rfl | rfl
    · have pair k := g.lower_pair_below_every_peak clean connected maxCount before
        (i := 0) (j := 1) (Or.inl rfl) (Or.inr rfl) (by intro k; fin_cases k <;> decide) upper k
      exact g.corner_target_floor_of_four_good_peaks (by decide : (0 : Fin 3) ≠ 1)
        (Or.inl rfl) (Or.inr rfl) (by intro k; fin_cases k <;> decide) four (fun a => pair (four a)) after
    · have pair k := g.lower_pair_below_every_peak clean connected maxCount before
        (i := 1) (j := 0) (Or.inr rfl) (Or.inl rfl) (by intro k; fin_cases k <;> decide) upper k
      exact g.corner_target_floor_of_four_good_peaks (by decide : (1 : Fin 3) ≠ 0)
        (Or.inr rfl) (Or.inl rfl) (by intro k; fin_cases k <;> decide) four (fun a => pair (four a)) after
  · exact (g.middle_not_weak clean j weak).elim
  · have bound : 6 ≤ b + (maximaAbove (g.peak a)).card :=
      ordinary_le_add_maximaAbove_of_deletion (g.peak a) before after
    have count : (maximaAbove (g.peak a)).card = 1 :=
      maximaAbove_card_of_isMax (g.peak_isMax a)
    omega

#print axioms middle_not_weak
#print axioms outside_minimum_not_weak
#print axioms repeated_middle_target_floor

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.Layout
