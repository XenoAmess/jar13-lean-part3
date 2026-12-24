module

public import FiniteTopologyFirstLossUnmarked447

@[expose] public section

namespace FiniteTopology.FirstLossUnmarked
open Topology FirstLossMasks.Listed FirstLossTable FirstLossCycleInterface
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32000

def Source (P : Type*) [PartialOrder P] : Prop :=
  ∃ r ∈ FirstLossTable.sources, ∃ o : StrictOrder 13 r, EitherOrder (CategoryOrder o) P

theorem source_dual {P : Type*} [PartialOrder P] (h : Source Pᵒᵈ) : Source P := by
  obtain ⟨r, listed, o, alt⟩ := h
  refine ⟨r, listed, o, ?_⟩
  rcases alt with forward | back
  · exact Or.inr ⟨(Classical.choice forward).dual⟩
  · exact Or.inl ⟨(Classical.choice back).dual⟩

theorem assign_source {P : Type*} [PartialOrder P] [DecidableEq P] {x : P}
    (weak : IsWeakPoint x)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (lost : ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2)
    {r : Rows} (listed : r ∈ entries.map Entry.rows) (o : StrictOrder 12 r)
    (lab : CategoryOrder o ≃o {z : P // z ≠ x}) : Source P := by
  obtain ⟨e, here, rfl⟩ := List.mem_map.mp listed
  obtain ⟨p, mem⟩ := retained weak (not_beat first lost) first lost o lab (List.all_eq_true.mp screened e here)
  have known := List.all_eq_true.mp (List.all_eq_true.mp matched e here)
    (p.descriptor.below, p.descriptor.above) mem
  rcases Bool.or_eq_true_iff.mp known with direct | reverse
  · exact ⟨_,List.contains_iff_mem.mp direct,p.order,Or.inl ⟨p.iso⟩⟩
  · have flipped : CategoryOrder p.order.dualRows ≃o Pᵒᵈ :=
      (show CategoryOrder p.order.dualRows ≃o (CategoryOrder p.order)ᵒᵈ from p.order.dualRowsOrderIso).trans
        p.iso.dual
    exact ⟨_,List.contains_iff_mem.mp reverse,p.order.dualRows,Or.inr ⟨flipped.dual⟩⟩

theorem assign_ordinary {P : Type*} [PartialOrder P] {x : P}
    {r : Rows} (listed : r ∈ pairs.map Pair.rows) (o : StrictOrder 12 r)
    (alt : EitherOrder (CategoryOrder o) {z : P // z ≠ x}) : Located x := by
  have give {q : Rows} (t : StrictOrder 12 q) (mem : q ∈ obstructions)
      (lab : CategoryOrder t ≃o {z : P // z ≠ x}) : Located x := by
    rcases List.mem_append.mp mem with old | more
    · exact Or.inl ⟨q,t,Or.inl ⟨old,⟨lab⟩⟩⟩
    · exact Or.inr (Or.inl ⟨q,more,t,⟨lab⟩⟩)
  obtain ⟨p, member, rfl⟩ := List.mem_map.mp listed
  obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid p member)
  rcases alt with direct | reverse
  · exact give o (List.mem_of_getElem? (beq_iff_eq.mp left)) (Classical.choice direct)
  · exact give o.dualRows (List.mem_of_getElem? (beq_iff_eq.mp right))
      ((show CategoryOrder o.dualRows ≃o (CategoryOrder o)ᵒᵈ from o.dualRowsOrderIso).trans
        (Classical.choice reverse))

theorem locate {P : Type*} [PartialOrder P] [Finite P] [DecidableEq P] {x : P}
    (weak : IsWeakPoint x)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (lost : ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2)
    (listed : Listed {z : P // z ≠ x}) : Located x := by
  obtain ⟨r, member, o, alt⟩ := listed
  rw [partition] at member
  simp only [List.mem_append] at member
  rcases member with ((ordinary | positive) | mixed) | source
  · exact assign_ordinary ordinary o alt
  · exact Or.inl ⟨r,o,Or.inr ⟨positive,alt⟩⟩
  · exact Or.inr (Or.inr (Or.inr ⟨r,mixed,o,alt⟩))
  · refine Or.inr (Or.inr (Or.inl ?_))
    rcases alt with direct | reverse
    · exact assign_source weak first lost source o (Classical.choice direct)
    let x' := OrderDual.toDual x
    let Q := {z : Pᵒᵈ // z ≠ x'}
    let lab : CategoryOrder o ≃o Q := (Classical.choice reverse).dual
    have absent : ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision Q 1)) 2 :=
      fun h => lost (firstCover_dual (P := Q) h)
    exact source_dual (assign_source (weakPoint_dual weak) (firstCover_dual first) absent source o lab)

#print axioms source_dual
#print axioms assign_source
#print axioms assign_ordinary
#print axioms locate
end FiniteTopology.FirstLossUnmarked