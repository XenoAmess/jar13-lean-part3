module

public import FiniteTopologyR865DeepSixSharedCornerFork436Layout

import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.Fork436Layout

open Topology ObstructionStructure

set_option maxRecDepth 22000
set_option maxHeartbeats 2100000

variable {P : Type*} [PartialOrder P]

theorem no_lower_contractible_at_low (g : Fork436Layout P) (i : Fin 4) :
    ¬ ContractibleSpace (WithUpperSet {p : P // p < g.low i}) := by
  intro contractible
  obtain ⟨p,_⟩ := (contractible_iff_id_nullhomotopic _).mp contractible
  exact p.ofUpperSet.property.not_ge (g.low_min i p.ofUpperSet.property.le)

theorem no_weak_outside_minimum (g : Fork436Layout P) (clean : NoBeat P) {i : Fin 4}
    (off0 : i≠0) (off1 : i≠1) : ¬ IsWeakPoint (g.low i) := by
  intro weak
  rcases weak with lower | upper
  · exact g.no_lower_contractible_at_low i lower
  · apply (clean (g.low i)).1
    apply upBeat_of_contractible_antichain_link _ _ upper
    intro a b le
    rcases g.above_corner_roles a.property with ⟨mid,equals⟩ | ⟨p,eqP⟩
    · exact ((g.no_other_min_below_middle (equals ▸ a.property)).elim off0 off1).elim
    · apply Subtype.ext
      change a.val ≤ b.val at le
      have maximal : IsMax a.val := eqP.symm ▸ g.peak_max p
      exact le.antisymm (maximal le)

theorem no_weak_lower_middle (g : Fork436Layout P) (clean : NoBeat P) {i : Fin 3}
    (foot : i=0 ∨ i=1) : ¬ IsWeakPoint (g.mid i) := by
  intro weak
  rcases weak with lower | upper
  · have only (p : P) (below : p < g.mid i) : p=g.low 0 ∨ p=g.low 1 := by
      rcases foot with rfl | rfl
      · exact (g.below_first _).mp below
      · exact (g.below_second _).mp below
    apply (clean (g.mid i)).2
    apply downBeat_of_contractible_antichain_link _ _ lower
    intro a b le
    apply Subtype.ext
    change a.val ≤ b.val at le
    rcases only b.val b.property with h | h
    · have min : IsMin b.val := h.symm ▸ g.low_min 0
      exact le.antisymm (min le)
    · have min : IsMin b.val := h.symm ▸ g.low_min 1
      exact le.antisymm (min le)
  · obtain ⟨a,above,noTop⟩ := g.exists_peak_above_only_lower_mid clean foot
    let Q := {p : P // g.mid i < p}
    let v : Q := ⟨g.peak a,above⟩
    have isolated (p : Q) (le : p≤v ∨ v≤p) : p=v := by
      apply Subtype.ext
      rcases le with inside | aboveP
      · change p.val ≤ g.peak a at inside
        rcases lt_or_eq_of_le inside with strict | eq
        · rcases g.roles p.val with ⟨l,h⟩ | ⟨j,h⟩ | ⟨b,h⟩
          · have min : IsMin p.val := h.symm ▸ g.low_min l
            exact (p.property.not_ge (min p.property.le)).elim
          · have eqTop := (g.strict_mid_below_mid.mp (h ▸ p.property)).1
            rw [eqTop] at h
            exact (noTop (h ▸ strict.le)).elim
          · have max : IsMax p.val := h.symm ▸ g.peak_max b
            exact (strict.not_ge (max strict.le)).elim
        · exact eq
      · change g.peak a ≤ p.val at aboveP
        exact (g.peak_max a aboveP).antisymm aboveP
    let w : Q := ⟨g.mid 2,g.strict_mid_below_mid.mpr ⟨rfl,foot⟩⟩
    have same := eq_of_isolated_in_contractible_upper upper v isolated w
    exact g.peak_ne_mid a 2 (congrArg Subtype.val same.symm)

theorem no_weak_top_middle (g : Fork436Layout P) (clean : NoBeat P) :
    ¬ IsWeakPoint (g.mid 2) := by
  intro weak
  rcases weak with lower | upper
  · let Q := {p : P // p < g.mid 2}
    let x : Q := ⟨g.low 0,g.corners_below_mid (Or.inl rfl) 2⟩
    let y : Q := ⟨g.low 1,g.corners_below_mid (Or.inr rfl) 2⟩
    let u : Q := ⟨g.mid 0,g.strict_mid_below_mid.mpr ⟨rfl,Or.inl rfl⟩⟩
    let v : Q := ⟨g.mid 1,g.strict_mid_below_mid.mpr ⟨rfl,Or.inr rfl⟩⟩
    have height {p q : Q} (edge : p < q) : IsMin p ∧ ¬ IsMin q := by
      refine ⟨?_,fun minimal => edge.not_ge (minimal edge.le)⟩
      have strict : p.val < q.val := edge
      have firstOrSecond : p.val=g.low 0 ∨ p.val=g.low 1 := by
        rcases (g.below_top_middle _).mp q.property with h | h | h | h
        · exact (strict.not_ge ((h.symm ▸ g.low_min 0) strict.le)).elim
        · exact (strict.not_ge ((h.symm ▸ g.low_min 1) strict.le)).elim
        · exact (g.below_first _).mp (h ▸ strict)
        · exact (g.below_second _).mp (h ▸ strict)
      intro z previous
      change z.val ≤ p.val at previous
      rcases firstOrSecond with h | h
      · have min : IsMin p.val := h.symm ▸ g.low_min 0
        exact min previous
      · have min : IsMin p.val := h.symm ▸ g.low_min 1
        exact min previous
    exact no_contractible_square_of_height_one (fun h => height h)
      (fun same => (by decide : (0 : Fin 4)≠1) (g.low_inj (congrArg Subtype.val same)))
      (fun same => (by decide : (0 : Fin 3)≠1) (g.mid_inj (congrArg Subtype.val same)))
      (show x<u from g.corners_below_mid (Or.inl rfl) 0)
      (show x<v from g.corners_below_mid (Or.inl rfl) 1)
      (show y<u from g.corners_below_mid (Or.inr rfl) 0)
      (show y<v from g.corners_below_mid (Or.inr rfl) 1) lower
  · apply (clean (g.mid 2)).1
    apply upBeat_of_contractible_antichain_link _ _ upper
    intro a b le
    obtain ⟨j,h⟩ := g.above_top_middle_peaks a.property
    apply Subtype.ext
    change a.val ≤ b.val at le
    have max : IsMax a.val := h.symm ▸ g.peak_max j
    exact le.antisymm (max le)

#print axioms no_weak_outside_minimum
#print axioms no_weak_lower_middle
#print axioms no_weak_top_middle

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.Fork436Layout