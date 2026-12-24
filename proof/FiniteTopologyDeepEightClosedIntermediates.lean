module

public import FiniteTopologyDeepEightOldDominatorBranches

@[expose] public section

namespace FiniteTopology.DeepEightScreen

/-- Both families of final descriptors are obstructed by checked old
beat dominators. -/
structure ClosedIntermediateWitness where
  base : Rows
  lower : OldDominator
  upper : OldDominator

def ClosedIntermediateWitness.check (w : ClosedIntermediateWitness) : Bool :=
  w.lower.blocksPrincipalLower w.base 11 && w.upper.blocksPrincipalUpper w.base 11

theorem ClosedIntermediateWitness.excludes (w : ClosedIntermediateWitness)
    (checked : w.check = true) {d : DownUpDescriptor}
    (listed : d ∈ beatInsertionDescriptorsAt 12 w.base 11)
    (order : StrictOrder 13 (appendDownUp 12 w.base d)) :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows order 11) 8 2 8 1 := by
  obtain ⟨lower, upper⟩ := Bool.and_eq_true_iff.mp checked
  exact (at_mark_in_a_principal_branch listed).elim
    (fun member => w.lower.exclude_principalLower lower member order)
    (fun member => w.upper.exclude_principalUpper upper member order)

#print axioms ClosedIntermediateWitness.excludes

end FiniteTopology.DeepEightScreen
