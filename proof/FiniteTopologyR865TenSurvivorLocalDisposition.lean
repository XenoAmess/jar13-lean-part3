module

public import FiniteTopologyR865TenOriginalFirstCoverClosedImage
public import FiniteTopologyLSWeakDeletionFirstMixedCocycleColouring
public import FiniteTopologyLSRowTransitions

@[expose] public section

namespace FiniteTopology.R865TenTargetReplay

open Topology

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) :
    Fintype (CategoryOrder order) := inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) :
    DecidableEq (CategoryOrder order) := inferInstanceAs (DecidableEq (Fin n))

def originalExceptionalTenRow : Rows := [896,1008,1008,1008,0,896,896,0,0,0]

/-- A fixed survivor row carries either its exceptional identity, an absent
target profile, or the original mixed obstruction at a checked relabeling. -/
inductive VerifiedTenSurvivorDisposition (r : Rows) : Prop
  | exceptional (same : r = originalExceptionalTenRow)
  | profile (excluded : ∀ (order : StrictOrder 10 r) {b : Nat}, 3 ≤ b →
      OrderCategoryDepthAt (CategoryOrder order) 2 2 b 2 → False)
  | mixed {model : Rows} {labels : Array Nat} (order : StrictOrder 10 model)
      (relabelled : rowRelabelingCheck 10 r model labels = true)
      (excluded : ¬ HasFirstMixedCocycleColouring (CategoryOrder order))

theorem VerifiedTenSurvivorDisposition.of_first_cover {r : Rows}
    (cover : ∀ order : StrictOrder 10 r,
      HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2) :
    VerifiedTenSurvivorDisposition r := by
  apply VerifiedTenSurvivorDisposition.profile
  intro order b _ after
  exact R865TenClosedImage.excludes_depth_two order (cover order) after

#print axioms VerifiedTenSurvivorDisposition.of_first_cover

end FiniteTopology.R865TenTargetReplay
