module

public import FiniteTopologyR865DeepSixRepeatedMiddleSquareObstruction
public import FiniteTopologyR865DeepSixTwoPrincipalContractibleUnion
public import FiniteTopologyR865DeepSixCommonLowerCornerRetraction
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle

open Topology ObstructionStructure

/-- The first two intermediate points have the same pair of minima. The
third has those same two minima and a third minimum below it. The intermediate
points are incomparable. -/
structure FlatExtra436 (P : Type*) [PartialOrder P] where
  point : (Fin 4 ⊕ Fin 3 ⊕ Fin 6) ≃ P
  minimum : ∀ i : Fin 4, IsMin (point (.inl i))
  maximum : ∀ a : Fin 6, IsMax (point (.inr (.inr a)))
  middleNotMax : ∀ i : Fin 3, ¬ IsMax (point (.inr (.inl i)))
  below_feet : ∀ (i : Fin 2) (p : P), p < point (.inr (.inl i.castSucc)) ↔
    p=point (.inl 0) ∨ p=point (.inl 1)
  below_third : ∀ p : P, p < point (.inr (.inl 2)) ↔
    p=point (.inl 0) ∨ p=point (.inl 1) ∨ p=point (.inl 2)

namespace FlatExtra436

variable {P : Type*} [PartialOrder P]

abbrev low (g : FlatExtra436 P) (i : Fin 4) := g.point (.inl i)
abbrev mid (g : FlatExtra436 P) (i : Fin 3) := g.point (.inr (.inl i))
abbrev peak (g : FlatExtra436 P) (a : Fin 6) := g.point (.inr (.inr a))
abbrev Link (g : FlatExtra436 P) (i : Fin 4) := {q : P // g.low i < q}

set_option maxRecDepth 22000
set_option maxHeartbeats 2300000

theorem low_inj (g : FlatExtra436 P) : Function.Injective g.low :=
  fun _ _ h => Sum.inl.inj (g.point.injective h)
theorem mid_inj (g : FlatExtra436 P) : Function.Injective g.mid :=
  fun _ _ h => Sum.inl.inj (Sum.inr.inj (g.point.injective h))
theorem peak_inj (g : FlatExtra436 P) : Function.Injective g.peak :=
  fun _ _ h => Sum.inr.inj (Sum.inr.inj (g.point.injective h))

theorem mid_ne_low (g : FlatExtra436 P) (i : Fin 3) (j : Fin 4) : g.mid i ≠ g.low j :=
  fun h => Sum.inr_ne_inl (g.point.injective h)
theorem peak_ne_low (g : FlatExtra436 P) (a : Fin 6) (j : Fin 4) : g.peak a ≠ g.low j :=
  fun h => Sum.inr_ne_inl (g.point.injective h)
theorem peak_ne_mid (g : FlatExtra436 P) (a : Fin 6) (i : Fin 3) : g.peak a ≠ g.mid i :=
  fun h => Sum.inr_ne_inl (Sum.inr.inj (g.point.injective h))

theorem roles (g : FlatExtra436 P) (q : P) :
    (∃ i, q=g.low i) ∨ (∃ i, q=g.mid i) ∨ (∃ a, q=g.peak a) := by
  cases h : g.point.symm q with
  | inl i => exact Or.inl ⟨i,(g.point.apply_symm_apply q).symm.trans (congrArg g.point h)⟩
  | inr rest =>
    cases rest with
    | inl i => exact Or.inr (Or.inl ⟨i,(g.point.apply_symm_apply q).symm.trans (congrArg g.point h)⟩)
    | inr a => exact Or.inr (Or.inr ⟨a,(g.point.apply_symm_apply q).symm.trans (congrArg g.point h)⟩)

theorem below_middle_is_low (g : FlatExtra436 P) {q : P} {i : Fin 3} (strict : q < g.mid i) :
    ∃ j : Fin 4, j≠3 ∧ q=g.low j := by
  fin_cases i
  · rcases (g.below_feet 0 _).mp strict with h | h
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
  · rcases (g.below_feet 1 _).mp strict with h | h
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
  · rcases (g.below_third _).mp strict with h | h | h
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩

theorem above_middle_is_peak (g : FlatExtra436 P) {q : P} {i : Fin 3} (strict : g.mid i < q) :
    ∃ a : Fin 6, q=g.peak a := by
  rcases g.roles q with ⟨j,rfl⟩ | ⟨j,rfl⟩ | last
  · exact (strict.not_ge (g.minimum j strict.le)).elim
  · obtain ⟨l,_,eq⟩ := g.below_middle_is_low strict
    exact (g.mid_ne_low i l eq).elim
  · exact last

theorem corner_below_middle (g : FlatExtra436 P) {c : Fin 4} (corner : c=0 ∨ c=1) (i : Fin 3) :
    g.low c < g.mid i := by
  have either := corner.imp (congrArg g.low) (congrArg g.low)
  fin_cases i
  · exact (g.below_feet 0 _).mpr either
  · exact (g.below_feet 1 _).mpr either
  · exact (g.below_third _).mpr (either.imp id Or.inl)

theorem corner_link_roles (g : FlatExtra436 P) {i : Fin 4} (q : g.Link i) :
    (∃ j, q.val=g.mid j) ∨ ∃ a, q.val=g.peak a := by
  rcases g.roles q.val with ⟨j,eq⟩ | rest
  · have forbidden : g.low i < g.low j := eq ▸ q.property
    exact (forbidden.not_ge (g.minimum j forbidden.le)).elim
  · exact rest

theorem strict_in_link (g : FlatExtra436 P) {i : Fin 4} {q p : g.Link i} (edge : q<p) :
    IsMin q ∧ ¬ IsMin p := by
  refine ⟨?_,fun min => edge.not_ge (min edge.le)⟩
  rcases g.corner_link_roles q with ⟨j,eq⟩ | ⟨a,eq⟩
  · intro w le
    rcases lt_or_eq_of_le le with strict | same
    · have h : w.val < g.mid j := eq ▸ strict
      obtain ⟨k,_,matched⟩ := g.below_middle_is_low h
      have forbidden : g.low i < g.low k := matched ▸ w.property
      exact (forbidden.not_ge (g.minimum k forbidden.le)).elim
    · exact same.ge
  · have max : IsMax q.val := eq.symm ▸ g.maximum a
    exact (edge.not_ge (max edge.le)).elim

theorem link_peak_has_middle (g : FlatExtra436 P) {i : Fin 4} {a : Fin 6}
    (upper : ContractibleSpace (WithUpperSet (g.Link i)))
    (reference : g.low i < g.mid 2) (above : g.low i < g.peak a) :
    ∃ j, g.low i < g.mid j ∧ g.mid j < g.peak a := by
  by_contra! forbidden
  let p : g.Link i := ⟨g.peak a,above⟩
  let t : g.Link i := ⟨g.mid 2,reference⟩
  have isolated (q : g.Link i) (le : q≤p ∨ p≤q) : q=p := by
    apply Subtype.ext
    rcases le with below | after
    · rcases lt_or_eq_of_le below with strict | same
      · have step : q.val < g.peak a := strict
        rcases g.corner_link_roles q with ⟨j,matched⟩ | ⟨a,matched⟩
        · exact (forbidden j (matched ▸ q.property) (matched ▸ step)).elim
        · have max : IsMax q.val := matched.symm ▸ g.maximum a
          exact (step.not_ge (max step.le)).elim
      · exact congrArg Subtype.val same
    · exact (g.maximum a after).antisymm after
  exact g.peak_ne_mid a 2 (congrArg Subtype.val (eq_of_isolated_in_contractible_upper upper p isolated t).symm)

theorem link_common_middle_unique (g : FlatExtra436 P) {c : Fin 4} (corner : c=0 ∨ c=1)
    (upper : ContractibleSpace (WithUpperSet (g.Link c))) {a b : Fin 6} (distinct : a≠b)
    {i j : Fin 3} (ia : g.mid i < g.peak a) (ib : g.mid i < g.peak b)
    (ja : g.mid j < g.peak a) (jb : g.mid j < g.peak b) : i=j := by
  by_contra apart
  let u : g.Link c := ⟨g.mid i,g.corner_below_middle corner i⟩
  let v : g.Link c := ⟨g.mid j,g.corner_below_middle corner j⟩
  let p : g.Link c := ⟨g.peak a,(g.corner_below_middle corner i).trans ia⟩
  let q : g.Link c := ⟨g.peak b,(g.corner_below_middle corner i).trans ib⟩
  exact no_contractible_square_of_height_one (fun edge => g.strict_in_link edge)
    (fun eq : u=v => apart (g.mid_inj (congrArg Subtype.val eq)))
    (fun eq : p=q => distinct (g.peak_inj (congrArg Subtype.val eq)))
    (show u<p from ia) (show u<q from ib) (show v<p from ja) (show v<q from jb) upper

#print axioms link_peak_has_middle
#print axioms link_common_middle_unique

end FlatExtra436
end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle
