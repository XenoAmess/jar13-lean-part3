module

public import FiniteTopologyR865AssembleElevenRoofFourProjectedGeometry
public import FiniteTopologyR865FourRoofOriginalEarlyProjectedBaseGate

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

theorem projected_geometry_of_early_empty_base {base : Rows}
    (listed : base ∈ originalExcludedEarlyBases) : ProjectedGeometry.{u} base [] := by
  have rejected := Array.all_eq_true'.mp old_early_base_rejection base listed
  have singleton : (#[base] : Array Rows).all projectedBaseRejected = true := by
    apply Array.all_eq_true'.mpr
    intro candidate member
    rw [Array.mem_singleton.mp member]
    exact rejected
  let part : WideRoofPairRange 7 4 #[base] :=
    ⟨0, 2^7 * 2^7, [], checkEmptyPairRange_of_rejected_projected_bases singleton _ _⟩
  apply ProjectedGeometry.of_full_interval part rfl rfl
  intro row impossible
  simp [part] at impossible

namespace FullProjectedBase.Base0115

def indexedModels : List (Nat × Rows) := links.map fun entry => (entry.1, entry.2.model)

theorem covers_projection : ProjectedGeometry.{u} base indexedModels :=
  ProjectedGeometry.of_full_interval part rfl rfl indexed_routes

end FullProjectedBase.Base0115

#print axioms projected_geometry_of_early_empty_base
#print axioms FullProjectedBase.Base0115.covers_projection

end FiniteTopology.R865OriginalElevenRoofFour
