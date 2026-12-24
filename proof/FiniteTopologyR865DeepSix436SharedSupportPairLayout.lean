module

public import FiniteTopologyR865DeepSixRepeatedMiddleSquareObstruction
public import FiniteTopologyR865DeepSixRepeatedMiddleFourMinimumCommonOutside

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle

open Topology ObstructionStructure

/-- A thirteen-point lower layout with two intermediate points above the same
two minima, and a different intermediate point above a different pair sharing
one of those minima. The top incidences are unrestricted. -/
structure SharedPair436 (P : Type*) [PartialOrder P] where
  point : (Fin 4 ⊕ (Fin 2 ⊕ Unit) ⊕ Fin 6) ≃ P
  minimum : ∀ i : Fin 4, IsMin (point (.inl i))
  maximum : ∀ i : Fin 6, IsMax (point (.inr (.inr i)))
  third_not_max : ¬ IsMax (point (.inr (.inl (.inr ()))))
  below_pair : ∀ i : Fin 2, ∀ p : P, p < point (.inr (.inl (.inl i))) ↔
    p = point (.inl 0) ∨ p = point (.inl 1)
  below_third : ∀ p : P, p < point (.inr (.inl (.inr ()))) ↔
    p = point (.inl 0) ∨ p = point (.inl 2)

namespace SharedPair436

variable {P : Type*} [PartialOrder P]

abbrev low (g : SharedPair436 P) (i : Fin 4) := g.point (.inl i)
abbrev foot (g : SharedPair436 P) (i : Fin 2) := g.point (.inr (.inl (.inl i)))
abbrev third (g : SharedPair436 P) := g.point (.inr (.inl (.inr ())))
abbrev peak (g : SharedPair436 P) (i : Fin 6) := g.point (.inr (.inr i))

theorem low_inj (g : SharedPair436 P) : Function.Injective g.low :=
  fun _ _ eq => Sum.inl.inj (g.point.injective eq)

theorem foot_inj (g : SharedPair436 P) : Function.Injective g.foot :=
  fun _ _ eq => Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (g.point.injective eq)))

theorem peak_inj (g : SharedPair436 P) : Function.Injective g.peak :=
  fun _ _ eq => Sum.inr.inj (Sum.inr.inj (g.point.injective eq))

theorem foot_ne_low (g : SharedPair436 P) (i : Fin 2) (a : Fin 4) : g.foot i ≠ g.low a :=
  fun eq => Sum.inr_ne_inl (g.point.injective eq)

theorem third_ne_low (g : SharedPair436 P) (a : Fin 4) : g.third ≠ g.low a :=
  fun eq => Sum.inr_ne_inl (g.point.injective eq)

theorem peak_ne_low (g : SharedPair436 P) (i : Fin 6) (a : Fin 4) : g.peak i ≠ g.low a :=
  fun eq => Sum.inr_ne_inl (g.point.injective eq)

theorem peak_ne_foot (g : SharedPair436 P) (i : Fin 6) (a : Fin 2) : g.peak i ≠ g.foot a :=
  fun eq => Sum.inr_ne_inl (Sum.inr.inj (g.point.injective eq))

theorem peak_ne_third (g : SharedPair436 P) (i : Fin 6) : g.peak i ≠ g.third :=
  fun eq => Sum.inr_ne_inl (Sum.inr.inj (g.point.injective eq))

theorem roles (g : SharedPair436 P) (p : P) :
    (∃ i, p = g.low i) ∨ (∃ i, p = g.foot i) ∨ p = g.third ∨ ∃ i, p = g.peak i := by
  have label := g.point.apply_symm_apply p
  cases key : g.point.symm p with
  | inl i =>
      exact Or.inl ⟨i,label.symm.trans (congrArg g.point key)⟩
  | inr rest =>
      cases rest with
      | inl inner =>
          cases inner with
          | inl i => exact Or.inr (Or.inl ⟨i,label.symm.trans (congrArg g.point key)⟩)
          | inr terminal =>
              cases terminal
              exact Or.inr (Or.inr (Or.inl (label.symm.trans (congrArg g.point key))))
      | inr i => exact Or.inr (Or.inr (Or.inr ⟨i,label.symm.trans (congrArg g.point key)⟩))


abbrev Link (g : SharedPair436 P) := {p : P // g.low 1 < p}

theorem link_roles (g : SharedPair436 P) (z : g.Link) :
    (∃ i, z.val = g.foot i) ∨ ∃ i, z.val = g.peak i := by
  rcases g.roles z.val with ⟨i,eq⟩ | foot | third | peak
  · have minimum : IsMin z.val := eq.symm ▸ g.minimum i
    exact (z.property.not_ge (minimum z.property.le)).elim
  · exact Or.inl foot
  · have edge : g.low 1 < g.third := third ▸ z.property
    rcases (g.below_third _).mp edge with first | last
    · exact ((by decide : (1 : Fin 4) ≠ 0) (g.low_inj first)).elim
    · exact ((by decide : (1 : Fin 4) ≠ 2) (g.low_inj last)).elim
  · exact Or.inr peak

theorem link_height (g : SharedPair436 P) {p q : g.Link} (ordered : p<q) :
    IsMin p ∧ ¬ IsMin q := by
  refine ⟨?_,fun h => ordered.not_ge (h ordered.le)⟩
  rcases g.link_roles p with ⟨i,eq⟩ | ⟨i,eq⟩
  · intro z le
    rcases lt_or_eq_of_le le with strict | same
    · have lt : z.val < g.foot i := eq ▸ strict
      rcases (g.below_pair i z.val).mp lt with first | last
      · have edge : g.low 1 < g.low 0 := by simpa only [first] using z.property
        exact (edge.not_ge (g.minimum 0 edge.le)).elim
      · have edge : g.low 1 < g.low 1 := by simpa only [last] using z.property
        exact (lt_irrefl _ edge).elim
    · exact same.ge
  · have maximal : IsMax p.val := eq.symm ▸ g.maximum i
    exact (ordered.not_ge (maximal ordered.le)).elim

theorem no_two_peaks_above_both_feet (g : SharedPair436 P)
    (contraction : ContractibleSpace (WithUpperSet g.Link))
    {p q : Fin 6} (distinct : p≠q)
    (p0 : g.foot 0 < g.peak p) (p1 : g.foot 1 < g.peak p)
    (q0 : g.foot 0 < g.peak q) (q1 : g.foot 1 < g.peak q) : False := by
  have l0 : g.low 1 < g.foot 0 := (g.below_pair 0 _).mpr (Or.inr rfl)
  have l1 : g.low 1 < g.foot 1 := (g.below_pair 1 _).mpr (Or.inr rfl)
  let x : g.Link := ⟨g.foot 0,l0⟩
  let y : g.Link := ⟨g.foot 1,l1⟩
  let a : g.Link := ⟨g.peak p,l0.trans p0⟩
  let b : g.Link := ⟨g.peak q,l0.trans q0⟩
  exact no_contractible_square_of_height_one (fun edge => g.link_height edge)
    (fun eq => (by decide : (0 : Fin 2) ≠ 1) (g.foot_inj (congrArg Subtype.val eq)))
    (fun eq => distinct (g.peak_inj (congrArg Subtype.val eq)))
    (show x<a from p0) (show x<b from q0) (show y<a from p1) (show y<b from q1) contraction

#print axioms no_two_peaks_above_both_feet

end SharedPair436
end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle
