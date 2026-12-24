module

public import FiniteTopologyModernDepthRiseFiveActual
public import FiniteTopologyModernDepthRiseFiveTargetNoFirst
public import FiniteTopologyModernDepthRiseFiveTargetEdgeAll

@[expose] public section

namespace FiniteTopology.ModernDepthRise.FiveActual

open Topology MarkedOrder

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def imageSupportAt (position : Nat) : Option Nat :=
  match position with
  | 71 => some 2381056
  | 83 => some 9986688
  | 87 => some 5551360
  | 96 => some 2643072
  | _ => none

private def clauseCovered (position : Nat) : Bool :=
  match imageSupportAt position with
  | none => decide (position ∈ FiveTargetEdges.positions)
  | some mask => (FiveTargetImages.bySupport mask).isSome &&
    FiveTargetColours.clauses[position]? == some (FiveTarget.supportIndices mask)

private theorem all_clauses_covered : (List.range 302).all clauseCovered = true := by
  decide +kernel

theorem survivor_denies_first_cover :
    ¬ HasCategoricalOpenCover
      (WithLowerSet (IteratedSubdivision (CategoryOrder FiveOrdinary.survivorOrder) 1)) 2 := by
  apply FiveTarget.no_first_of_verified_clauses
  intro position clause observed
  have count : FiveTargetColours.clauses.size = 302 := rfl
  have less : position < 302 := by
    by_contra advanced
    have none : FiveTargetColours.clauses[position]? = none := Array.getElem?_eq_none (by omega)
    rw [observed] at none
    contradiction
  have covered := List.all_eq_true.mp all_clauses_covered position (List.mem_range.mpr less)
  cases selected : imageSupportAt position with
  | none =>
    have present : position ∈ FiveTargetEdges.positions := by
      simpa only [clauseCovered, selected, decide_eq_true_eq] using covered
    obtain ⟨row, verified, align⟩ := FiveTargetEdges.checked_at present
    change row.check FiveOrdinary.survivorOrder FiveTarget.facets = true at verified
    change FiveTargetColours.clauses[position]? = some (FiveTarget.supportIndices row.support)
      at align
    exact Or.inl ⟨row, verified, Option.some.inj (align.symm.trans observed)⟩
  | some mask =>
    have verified : (FiveTargetImages.bySupport mask).isSome = true ∧
        FiveTargetColours.clauses[position]? = some (FiveTarget.supportIndices mask) := by
      simpa only [clauseCovered, selected, Bool.and_eq_true, beq_iff_eq] using covered
    exact Or.inr ⟨mask, verified.1, Option.some.inj (verified.2.symm.trans observed)⟩

theorem realizes : HasAtlasProfile witness 5 1 5 2 :=
  realizes_of_first_cover_denial survivor_denies_first_cover

#print axioms survivor_denies_first_cover
#print axioms realizes

end FiniteTopology.ModernDepthRise.FiveActual
