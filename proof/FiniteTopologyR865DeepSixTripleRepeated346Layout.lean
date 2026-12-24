module

public import FiniteTopologyR865DeepSixSharedCornerFork436ActualFloor
public import FiniteTopologyR865DeepSixFourMiddleIncidenceBound
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle

open Topology ObstructionStructure

/-- Three intermediate points have the same two strict predecessors, while
the fourth intermediate point lies above all three minima. -/
structure TripleRepeated346 (P : Type*) [PartialOrder P] where
  point : (Fin 3 ⊕ (Fin 3 ⊕ Unit) ⊕ Fin 6) ≃ P
  low_min : ∀ i : Fin 3, IsMin (point (.inl i))
  peak_max : ∀ i : Fin 6, IsMax (point (.inr (.inr i)))
  middle_not_max : ∀ i : Fin 3 ⊕ Unit, ¬ IsMax (point (.inr (.inl i)))
  below_repeated : ∀ (i : Fin 3) (p : P), p < point (.inr (.inl (.inl i))) ↔
    p=point (.inl 0) ∨ p=point (.inl 1)
  below_special : ∀ p : P, p < point (.inr (.inl (.inr ()))) ↔ ∃ i : Fin 3, p=point (.inl i)

namespace TripleRepeated346

variable {P : Type*} [PartialOrder P]

abbrev low (g : TripleRepeated346 P) (i : Fin 3) := g.point (.inl i)
abbrev mid (g : TripleRepeated346 P) (i : Fin 3 ⊕ Unit) := g.point (.inr (.inl i))
abbrev special (g : TripleRepeated346 P) := g.mid (.inr ())
abbrev peak (g : TripleRepeated346 P) (i : Fin 6) := g.point (.inr (.inr i))
abbrev Link (g : TripleRepeated346 P) (i : Fin 3) := {p : P // g.low i < p}

set_option maxRecDepth 22000
set_option maxHeartbeats 1700000

theorem low_inj (g : TripleRepeated346 P) : Function.Injective g.low :=
  fun _ _ h => Sum.inl.inj (g.point.injective h)
theorem mid_inj (g : TripleRepeated346 P) : Function.Injective g.mid :=
  fun _ _ h => Sum.inl.inj (Sum.inr.inj (g.point.injective h))
theorem peak_inj (g : TripleRepeated346 P) : Function.Injective g.peak :=
  fun _ _ h => Sum.inr.inj (Sum.inr.inj (g.point.injective h))

theorem mid_ne_low (g : TripleRepeated346 P) (i : Fin 3 ⊕ Unit) (j : Fin 3) :
    g.mid i ≠ g.low j := fun h => Sum.inr_ne_inl (g.point.injective h)
theorem peak_ne_low (g : TripleRepeated346 P) (a : Fin 6) (j : Fin 3) :
    g.peak a ≠ g.low j := fun h => Sum.inr_ne_inl (g.point.injective h)
theorem peak_ne_mid (g : TripleRepeated346 P) (a : Fin 6) (i : Fin 3 ⊕ Unit) :
    g.peak a ≠ g.mid i := fun h => Sum.inr_ne_inl (Sum.inr.inj (g.point.injective h))

theorem roles (g : TripleRepeated346 P) (p : P) :
    (∃ i, p=g.low i) ∨ (∃ i, p=g.mid i) ∨ (∃ a, p=g.peak a) := by
  cases matched : g.point.symm p with
  | inl i => exact Or.inl ⟨i,(g.point.apply_symm_apply p).symm.trans (congrArg g.point matched)⟩
  | inr right =>
    cases right with
    | inl i => exact Or.inr (Or.inl ⟨i,(g.point.apply_symm_apply p).symm.trans (congrArg g.point matched)⟩)
    | inr a => exact Or.inr (Or.inr ⟨a,(g.point.apply_symm_apply p).symm.trans (congrArg g.point matched)⟩)

theorem below_middle_is_low (g : TripleRepeated346 P) {p : P} {i : Fin 3 ⊕ Unit}
    (strict : p < g.mid i) : ∃ j : Fin 3, p=g.low j := by
  rcases i with i | ⟨⟩
  · rcases (g.below_repeated i _).mp strict with eq | eq
    · exact ⟨0,eq⟩
    · exact ⟨1,eq⟩
  · exact (g.below_special _).mp strict

theorem above_middle_is_peak (g : TripleRepeated346 P) {p : P} {i : Fin 3 ⊕ Unit}
    (strict : g.mid i < p) : ∃ a : Fin 6, p=g.peak a := by
  rcases g.roles p with ⟨j,rfl⟩ | ⟨j,rfl⟩ | tail
  · exact (strict.not_ge (g.low_min j strict.le)).elim
  · obtain ⟨k,eq⟩ := g.below_middle_is_low strict
    exact (g.mid_ne_low i k eq).elim
  · exact tail

theorem corner_below_middle (g : TripleRepeated346 P) {c : Fin 3} (corner : c=0 ∨ c=1)
    (i : Fin 3 ⊕ Unit) : g.low c < g.mid i := by
  rcases i with i | ⟨⟩
  · apply (g.below_repeated i _).mpr
    exact corner.imp (congrArg g.low) (congrArg g.low)
  · exact (g.below_special _).mpr ⟨c,rfl⟩

theorem above_corner_roles (g : TripleRepeated346 P) {c : Fin 3} {q : P} (edge : g.low c < q) :
    (∃ i, q=g.mid i) ∨ (∃ a, q=g.peak a) := by
  rcases g.roles q with ⟨j,rfl⟩ | tail
  · exact (edge.not_ge (g.low_min j edge.le)).elim
  · exact tail

theorem strict_in_upper (g : TripleRepeated346 P) {c : Fin 3} {q v : g.Link c}
    (edge : q < v) : IsMin q ∧ ¬ IsMin v := by
  refine ⟨?_,fun h => edge.not_ge (h edge.le)⟩
  have strict : q.val < v.val := edge
  rcases g.above_corner_roles q.property with ⟨i,matched⟩ | ⟨a,matched⟩
  · intro w le
    change w.val ≤ q.val at le
    change q.val ≤ w.val
    rcases lt_or_eq_of_le le with below | same
    · obtain ⟨j,h⟩ := g.below_middle_is_low (matched ▸ below)
      have smaller : g.low c < g.low j := h ▸ w.property
      exact (smaller.not_ge (g.low_min j smaller.le)).elim
    · exact same.ge
  · have maximal : IsMax q.val := matched.symm ▸ g.peak_max a
    exact (strict.not_ge (maximal strict.le)).elim

theorem no_lower_link_at_minimum (g : TripleRepeated346 P) (c : Fin 3) :
    ¬ ContractibleSpace (WithUpperSet {p : P // p < g.low c}) := by
  intro link
  obtain ⟨p,_⟩ := (contractible_iff_id_nullhomotopic _).mp link
  exact p.ofUpperSet.property.not_ge (g.low_min c p.ofUpperSet.property.le)

theorem middle_not_weak (g : TripleRepeated346 P) (clean : NoBeat P) (i : Fin 3 ⊕ Unit) :
    ¬ IsWeakPoint (g.mid i) := by
  rintro (low | high)
  · apply (clean (g.mid i)).2
    apply downBeat_of_contractible_antichain_link _ _ low
    intro a b le
    have order : a.val ≤ b.val := le
    obtain ⟨l,matched⟩ := g.below_middle_is_low b.property
    have min : IsMin b.val := matched.symm ▸ g.low_min l
    exact Subtype.ext (order.antisymm (min order))
  · apply (clean (g.mid i)).1
    apply upBeat_of_contractible_antichain_link _ _ high
    intro a b le
    have order : a.val ≤ b.val := le
    obtain ⟨l,matched⟩ := g.above_middle_is_peak a.property
    have max : IsMax a.val := matched.symm ▸ g.peak_max l
    exact Subtype.ext (order.antisymm (max order))

theorem contractible_corner_peaks_have_middle (g : TripleRepeated346 P) {c : Fin 3}
    (contractible : ContractibleSpace (WithUpperSet (g.Link c)))
    {a : Fin 6} (edge : g.low c < g.peak a) : ∃ i, g.low c < g.mid i ∧ g.mid i < g.peak a := by
  by_contra! none
  let v : g.Link c := ⟨g.peak a,edge⟩
  have isolated (q : g.Link c) (related : q≤v ∨ v≤q) : q=v := by
    apply Subtype.ext
    rcases related with le | le
    · change q.val ≤ g.peak a at le
      rcases lt_or_eq_of_le le with strict | eq
      · rcases g.above_corner_roles q.property with ⟨i,matched⟩ | ⟨b,matched⟩
        · exact (none i (matched ▸ q.property) (matched ▸ strict)).elim
        · have max : IsMax q.val := matched.symm ▸ g.peak_max b
          exact (strict.not_ge (max strict.le)).elim
      · exact eq
    · change g.peak a ≤ q.val at le
      exact (g.peak_max a le).antisymm le
  let h : g.Link c := ⟨g.special,(g.below_special _).mpr ⟨c,rfl⟩⟩
  have same := eq_of_isolated_in_contractible_upper contractible v isolated h
  exact g.peak_ne_mid a (.inr ()) (congrArg Subtype.val same.symm)

theorem outside_minimum_not_weak (g : TripleRepeated346 P) (clean : NoBeat P) :
    ¬ IsWeakPoint (g.low 2) := by
  rintro (lower | upper)
  · exact g.no_lower_link_at_minimum 2 lower
  · apply (clean (g.low 2)).1
    refine ⟨g.special,(g.below_special _).mpr ⟨2,rfl⟩,?_⟩
    intro q above
    have only {i : Fin 3 ⊕ Unit} (edge : g.low 2 < g.mid i) : g.mid i=g.special := by
      rcases i with i | ⟨⟩
      · rcases (g.below_repeated i _).mp edge with matched | matched
        · exact ((by decide : (2:Fin 3)≠0) (g.low_inj matched)).elim
        · exact ((by decide : (2:Fin 3)≠1) (g.low_inj matched)).elim
      · rfl
    rcases g.above_corner_roles above with ⟨i,matched⟩ | ⟨a,rfl⟩
    · exact ((only (matched ▸ above)).symm.trans matched.symm).le
    · obtain ⟨i,aboveLow,edge⟩ := g.contractible_corner_peaks_have_middle upper above
      exact (only aboveLow).symm.le.trans edge.le

#print axioms middle_not_weak
#print axioms outside_minimum_not_weak
#print axioms contractible_corner_peaks_have_middle

end TripleRepeated346
end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle
