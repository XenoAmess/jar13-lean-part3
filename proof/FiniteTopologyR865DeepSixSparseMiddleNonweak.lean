module

public import FiniteTopologyR865DeepSixUniqueNonExtremeLink
public import FiniteTopologyR865DeepSixOriginalMaximaAboveBound

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold

open Topology ObstructionStructure RepeatedMiddle

/-- A labeling occurs in three layers, with arbitrary comparisons allowed
among the designated middle vertices. -/
structure LayerEndpoints (P : Type*) [PartialOrder P] (m t h : Nat) where
  labels : Fin m ⊕ Fin t ⊕ Fin h ≃ P
  minLow : ∀ i, IsMin (labels (.inl i))
  maxHigh : ∀ a, IsMax (labels (.inr (.inr a)))

namespace LayerEndpoints

variable {P : Type*} [PartialOrder P] {m t h : Nat}

abbrev low (g : LayerEndpoints P m t h) (i : Fin m) := g.labels (.inl i)
abbrev mid (g : LayerEndpoints P m t h) (i : Fin t) := g.labels (.inr (.inl i))
abbrev peak (g : LayerEndpoints P m t h) (i : Fin h) := g.labels (.inr (.inr i))

theorem roles (g : LayerEndpoints P m t h) (p : P) :
    (∃ i,p=g.low i) ∨ (∃ j,p=g.mid j) ∨ ∃ a,p=g.peak a := by
  obtain ⟨label,rfl⟩ := g.labels.surjective p
  rcases label with i | (j | a)
  · exact Or.inl ⟨i,rfl⟩
  · exact Or.inr (Or.inl ⟨j,rfl⟩)
  · exact Or.inr (Or.inr ⟨a,rfl⟩)

theorem mid_ne_peak (g : LayerEndpoints P m t h) (j : Fin t) (a : Fin h) : g.mid j≠g.peak a :=
  fun eq => Sum.inl_ne_inr (Sum.inr.inj (g.labels.injective eq))

theorem no_weak_sparse_middle (g : LayerEndpoints P m t h) (clean : NoBeat P) (i : Fin t)
    (lowerUnique : ∀ j k, g.mid j<g.mid i → g.mid k<g.mid i → j=k)
    (upperUnique : ∀ j k, g.mid i<g.mid j → g.mid i<g.mid k → j=k) :
    ¬ IsWeakPoint (g.mid i) := by
  rintro (lowContractible | highContractible)
  · apply (clean (g.mid i)).2
    by_cases one : ∃ j, g.mid j<g.mid i
    · obtain ⟨j,jBelow⟩ := one
      let center : {q : P // q<g.mid i} := ⟨g.mid j,jBelow⟩
      have otherMinimal (q : {q : P // q<g.mid i}) (notCenter : q≠center) : IsMin q := by
        rcases g.roles q.val with ⟨l,eq⟩ | ⟨l,eq⟩ | ⟨a,eq⟩
        · have min : IsMin q.val := eq.symm ▸ g.minLow l
          intro p le
          exact min le
        · have actual : g.mid l<g.mid i := eq ▸ q.property
          exact (notCenter (Subtype.ext (eq.trans (congrArg g.mid (lowerUnique l j actual jBelow))))).elim
        · have max : IsMax q.val := eq.symm ▸ g.maxHigh a
          exact (q.property.not_ge (max q.property.le)).elim
      refine ⟨g.mid j,jBelow,?_⟩
      intro p enters
      exact all_below_unique_possible_nonminimum lowContractible center otherMinimal ⟨p,enters⟩
    · apply downBeat_of_contractible_antichain_link _ _ lowContractible
      intro p q le
      rcases g.roles q.val with ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨a,eq⟩
      · have min : IsMin q.val := eq.symm ▸ g.minLow j
        have edge : p.val≤q.val := le
        exact Subtype.ext (edge.antisymm (min edge))
      · exact (one ⟨j,eq ▸ q.property⟩).elim
      · have max : IsMax q.val := eq.symm ▸ g.maxHigh a
        exact (q.property.not_ge (max q.property.le)).elim
  · apply (clean (g.mid i)).1
    by_cases one : ∃ j, g.mid i<g.mid j
    · obtain ⟨j,jAbove⟩ := one
      let center : {q : P // g.mid i<q} := ⟨g.mid j,jAbove⟩
      have otherMaximal (q : {q : P // g.mid i<q}) (notCenter : q≠center) : IsMax q := by
        rcases g.roles q.val with ⟨l,eq⟩ | ⟨l,eq⟩ | ⟨a,eq⟩
        · have min : IsMin q.val := eq.symm ▸ g.minLow l
          exact (q.property.not_ge (min q.property.le)).elim
        · have actual : g.mid i<g.mid l := eq ▸ q.property
          exact (notCenter (Subtype.ext (eq.trans (congrArg g.mid (upperUnique l j actual jAbove))))).elim
        · have max : IsMax q.val := eq.symm ▸ g.maxHigh a
          intro p le
          exact max le
      refine ⟨g.mid j,jAbove,?_⟩
      intro p enters
      exact all_above_unique_possible_nonmaximum highContractible center otherMaximal ⟨p,enters⟩
    · apply upBeat_of_contractible_antichain_link _ _ highContractible
      intro p q le
      rcases g.roles p.val with ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨a,eq⟩
      · have min : IsMin p.val := eq.symm ▸ g.minLow j
        exact (p.property.not_ge (min p.property.le)).elim
      · exact (one ⟨j,eq ▸ p.property⟩).elim
      · have max : IsMax p.val := eq.symm ▸ g.maxHigh a
        have edge : p.val≤q.val := le
        exact Subtype.ext (edge.antisymm (max edge))

#print axioms no_weak_sparse_middle

end LayerEndpoints
end FiniteTopology.R865DeepSixThreshold