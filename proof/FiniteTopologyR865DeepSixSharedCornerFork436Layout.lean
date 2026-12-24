module

public import FiniteTopologyR865DeepSixRepeatedMiddleFourMinimumActualFloor
public import FiniteTopologyR865DeepSixCommonLowerCornerRetraction
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle

open Topology ObstructionStructure

/-- The lower two intermediate points have the same two lower corners.
Both are strictly below the third intermediate point. -/
structure Fork436Layout (P : Type*) [PartialOrder P] where
  point : (Fin 4 ⊕ Fin 3 ⊕ Fin 6) ≃ P
  low_min : ∀ i : Fin 4, IsMin (point (.inl i))
  peak_max : ∀ i : Fin 6, IsMax (point (.inr (.inr i)))
  mid_not_max : ∀ i : Fin 3, ¬ IsMax (point (.inr (.inl i)))
  below_first : ∀ p : P, p < point (.inr (.inl 0)) ↔ p=point (.inl 0) ∨ p=point (.inl 1)
  below_second : ∀ p : P, p < point (.inr (.inl 1)) ↔ p=point (.inl 0) ∨ p=point (.inl 1)
  below_top_middle : ∀ p : P, p < point (.inr (.inl 2)) ↔
    p=point (.inl 0) ∨ p=point (.inl 1) ∨ p=point (.inr (.inl 0)) ∨ p=point (.inr (.inl 1))

namespace Fork436Layout

variable {P : Type*} [PartialOrder P]

abbrev low (g : Fork436Layout P) (i : Fin 4) := g.point (.inl i)
abbrev mid (g : Fork436Layout P) (i : Fin 3) := g.point (.inr (.inl i))
abbrev peak (g : Fork436Layout P) (i : Fin 6) := g.point (.inr (.inr i))

theorem low_inj (g : Fork436Layout P) : Function.Injective g.low :=
  fun _ _ h => Sum.inl.inj (g.point.injective h)
theorem mid_inj (g : Fork436Layout P) : Function.Injective g.mid :=
  fun _ _ h => Sum.inl.inj (Sum.inr.inj (g.point.injective h))
theorem peak_inj (g : Fork436Layout P) : Function.Injective g.peak :=
  fun _ _ h => Sum.inr.inj (Sum.inr.inj (g.point.injective h))

theorem mid_ne_low (g : Fork436Layout P) (a : Fin 3) (b : Fin 4) : g.mid a ≠ g.low b :=
  fun h => Sum.inr_ne_inl (g.point.injective h)
theorem peak_ne_low (g : Fork436Layout P) (a : Fin 6) (b : Fin 4) : g.peak a ≠ g.low b :=
  fun h => Sum.inr_ne_inl (g.point.injective h)
theorem peak_ne_mid (g : Fork436Layout P) (a : Fin 6) (b : Fin 3) : g.peak a ≠ g.mid b :=
  fun h => Sum.inr_ne_inl (Sum.inr.inj (g.point.injective h))

theorem roles (g : Fork436Layout P) (p : P) :
    (∃ i, p=g.low i) ∨ (∃ i, p=g.mid i) ∨ (∃ i, p=g.peak i) := by
  cases h : g.point.symm p with
  | inl i => exact Or.inl ⟨i,(g.point.apply_symm_apply p).symm.trans (congrArg g.point h)⟩
  | inr rest =>
    cases rest with
    | inl i => exact Or.inr (Or.inl ⟨i,(g.point.apply_symm_apply p).symm.trans (congrArg g.point h)⟩)
    | inr i => exact Or.inr (Or.inr ⟨i,(g.point.apply_symm_apply p).symm.trans (congrArg g.point h)⟩)

theorem corners_below_mid (g : Fork436Layout P) {j : Fin 4} (corner : j=0 ∨ j=1)
    (a : Fin 3) : g.low j < g.mid a := by
  rcases corner with rfl | rfl <;> fin_cases a
  · exact (g.below_first _).mpr (Or.inl rfl)
  · exact (g.below_second _).mpr (Or.inl rfl)
  · exact (g.below_top_middle _).mpr (Or.inl rfl)
  · exact (g.below_first _).mpr (Or.inr rfl)
  · exact (g.below_second _).mpr (Or.inr rfl)
  · exact (g.below_top_middle _).mpr (Or.inr (Or.inl rfl))

theorem strict_mid_below_mid (g : Fork436Layout P) {a b : Fin 3} :
    g.mid a < g.mid b ↔ b=2 ∧ (a=0 ∨ a=1) := by
  constructor
  · intro strict
    fin_cases b
    · exact (((g.below_first _).mp strict).elim (g.mid_ne_low a 0) (g.mid_ne_low a 1)).elim
    · exact (((g.below_second _).mp strict).elim (g.mid_ne_low a 0) (g.mid_ne_low a 1)).elim
    · refine ⟨rfl,?_⟩
      rcases (g.below_top_middle _).mp strict with h | h | h | h
      · exact (g.mid_ne_low a 0 h).elim
      · exact (g.mid_ne_low a 1 h).elim
      · exact Or.inl (g.mid_inj h)
      · exact Or.inr (g.mid_inj h)
  · rintro ⟨rfl,rfl | rfl⟩
    · exact (g.below_top_middle _).mpr (Or.inr (Or.inr (Or.inl rfl)))
    · exact (g.below_top_middle _).mpr (Or.inr (Or.inr (Or.inr rfl)))

theorem no_other_min_below_middle (g : Fork436Layout P) {i : Fin 4} {j : Fin 3}
    (below : g.low i < g.mid j) : i=0 ∨ i=1 := by
  fin_cases j
  · exact ((g.below_first _).mp below).imp (fun eq => g.low_inj eq) (fun eq => g.low_inj eq)
  · exact ((g.below_second _).mp below).imp (fun eq => g.low_inj eq) (fun eq => g.low_inj eq)
  · rcases (g.below_top_middle _).mp below with h | h | h | h
    · exact Or.inl (g.low_inj h)
    · exact Or.inr (g.low_inj h)
    · exact (g.mid_ne_low 0 i h.symm).elim
    · exact (g.mid_ne_low 1 i h.symm).elim

abbrev UpperCorner (g : Fork436Layout P) (i : Fin 4) := {p : P // g.low i < p}

theorem above_corner_roles (g : Fork436Layout P) {i : Fin 4} {p : P} (above : g.low i < p) :
    (∃ a, p=g.mid a) ∨ ∃ b, p=g.peak b := by
  rcases g.roles p with ⟨i,rfl⟩ | h
  · exact (above.not_ge (g.low_min i above.le)).elim
  · exact h

theorem above_top_middle_peaks (g : Fork436Layout P) {p : P} (above : g.mid 2 < p) :
    ∃ a, p=g.peak a := by
  rcases g.roles p with ⟨a,rfl⟩ | ⟨a,rfl⟩ | h
  · exact (above.not_ge (g.low_min a above.le)).elim
  · rcases (g.strict_mid_below_mid.mp above).2 with h | h
    · exact ((by decide : (2:Fin 3)≠0) h).elim
    · exact ((by decide : (2:Fin 3)≠1) h).elim
  · exact h

theorem exists_peak_above_top_middle (g : Fork436Layout P) :
    ∃ a, g.mid 2 < g.peak a := by
  obtain ⟨p,lt⟩ := not_isMax_iff.mp (g.mid_not_max 2)
  obtain ⟨a,rfl⟩ := g.above_top_middle_peaks lt
  exact ⟨a,lt⟩

theorem two_peaks_above_top_middle (g : Fork436Layout P) (clean : NoBeat P) :
    ∃ a b : Fin 6, a≠b ∧ g.mid 2 < g.peak a ∧ g.mid 2 < g.peak b := by
  obtain ⟨a,aAbove⟩ := g.exists_peak_above_top_middle
  have other : ∃ p : P, g.mid 2 < p ∧ ¬g.peak a ≤ p := by
    by_contra! least
    exact (clean (g.mid 2)).1 ⟨g.peak a,aAbove,least⟩
  obtain ⟨p,above,notBefore⟩ := other
  obtain ⟨b,rfl⟩ := g.above_top_middle_peaks above
  exact ⟨a,b,fun eq => notBefore (eq ▸ le_rfl),aAbove,above⟩

theorem exists_peak_above_only_lower_mid (g : Fork436Layout P) (clean : NoBeat P) {i : Fin 3}
    (lowMid : i=0 ∨ i=1) : ∃ a, g.mid i < g.peak a ∧ ¬g.mid 2 ≤ g.peak a := by
  have below := g.strict_mid_below_mid.mpr ⟨rfl,lowMid⟩
  have other : ∃ p : P, g.mid i < p ∧ ¬g.mid 2 ≤ p := by
    by_contra! least
    exact (clean (g.mid i)).1 ⟨g.mid 2,below,least⟩
  obtain ⟨p,lt,noTop⟩ := other
  rcases g.roles p with ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩
  · exact (lt.not_ge (g.low_min a lt.le)).elim
  · obtain ⟨rfl,_⟩ := g.strict_mid_below_mid.mp lt
    exact (noTop le_rfl).elim
  · exact ⟨a,lt,noTop⟩

#print axioms exists_peak_above_only_lower_mid
#print axioms two_peaks_above_top_middle

end Fork436Layout
end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle