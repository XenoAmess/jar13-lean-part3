module

public import FiniteTopologyFirstLossAssign447

@[expose] public section

namespace FiniteTopology.FirstLossUnmarked
open Topology FirstLossTable FirstLossCycleInterface
set_option autoImplicit false

/-- Neither an endpoint value on the source nor a later cover of the
survivor is needed. The only topological assumption besides weakness is
the loss of a two-cover on the first subdivision. -/
theorem lower {P : Type*} [PartialOrder P] [Finite P] {x : P}
    (weak : IsWeakPoint x)
    (first : HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision P)) 2)
    (lost : ¬ HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision {z : P // z ≠ x})) 2)
    (listed : Listed {z : P // z ≠ x}) :
    ¬ HasCategoricalOpenCover (WithLowerSet {z : P // z ≠ x}) 3 := by
  classical
  rcases locate weak first lost listed with old | later | source | mixed
  · obtain ⟨r,o,original | positive⟩ := old
    · exact FirstLossFourPeaks.no_three original.1 o (Classical.choice original.2)
    have cover : HasCategoricalOpenCover
        (WithLowerSet (BarycentricSubdivision (CategoryOrder o))) 2 :=
      FirstLossFourPeaks.first positive.1 o
    refine False.elim (lost ?_)
    rcases positive.2 with direct | reverse
    · exact cover.of_homeomorph
        (lowerSetHomeomorph (barycentricOrderIso (Classical.choice direct)).symm)
    · exact cover.of_homeomorph (lowerSetHomeomorph
        ((firstSubdivision_dual_orderIso (CategoryOrder o)).trans
          (barycentricOrderIso (Classical.choice reverse))).symm)
  · obtain ⟨r, inside, o, lab⟩ := later
    exact FirstLossMorePeaks.no_three inside o (Classical.choice lab)
  · obtain ⟨r, inside, o, alt⟩ := source
    rcases alt with direct | reverse
    · exact (FirstLossTable.noFirst inside o (Classical.choice direct) first).elim
    · have flipped : CategoryOrder o ≃o Pᵒᵈ := (Classical.choice reverse).dual
      exact (FirstLossTable.noFirst inside o flipped (firstCover_dual (P := P) first)).elim
  · obtain ⟨r, inside, o, alt⟩ := mixed
    exact (noMixed inside o (FirstLossCycleInterface.restrict weak first alt)).elim

#print axioms lower
end FiniteTopology.FirstLossUnmarked