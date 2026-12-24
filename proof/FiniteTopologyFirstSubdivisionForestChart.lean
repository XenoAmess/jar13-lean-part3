module

public import FiniteTopologyFirstSubdivisionSpan

@[expose] public section

namespace FiniteTopology.ChainIntervals.First
open Set Topology SimpleGraph ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {C : Type v} [PartialOrder C]


open ContinuousMap

/-- The union of the closed simplices in a family, as a lower open
in the finite face poset. -/
def chart (A : Set (BarycentricSubdivision C)) :
    Set (WithLowerSet (BarycentricSubdivision C)) :=
  {s | ∃ t ∈ A, WithLowerSet.ofLowerSet s ≤ t}

theorem categorical [Finite C] (base : C)
    (paths : ∀ y : C, (comparabilitySetoid C).r y base)
    {A : Set (BarycentricSubdivision C)} (sat : Saturated A)
    (line : LinearIntervals C)
    (acyclic : (hasse (Span A line)).IsAcyclic) :
    IsCategoricalOpen (chart A) := by
  classical
  let D := BarycentricSubdivision C
  let : PartialOrder (WithLowerSet D) := inferInstanceAs (PartialOrder D)
  let : Finite (WithLowerSet D) := inferInstanceAs (Finite D)
  let W := chart A
  let face (s : W) : D := WithLowerSet.ofLowerSet s.val
  let f : C → Span A line := Span.mk
  let g := project A line
  let lift : W →o BarycentricSubdivision (Span A line) := by
    refine ⟨fun s => ⟨(face s).val.image f, (face s).property.1.image _, ?_⟩, ?_⟩
    · intro x hx y hy _
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨t, ht, below⟩ := s.property
      exact (barycentric_comparable (face s) hu hv).imp
        (along sat line ht (below hu) (below hv))
        (along sat line ht (below hv) (below hu))
    · intro a b h
      exact Finset.image_subset_image (show (face a).val ⊆ (face b).val from h)
  let into := (WithLowerSet.map lift).comp (liftLowerSubspace W)
  have agrees : (WithLowerSet.map (barycentricMap g)).comp into =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(W, WithLowerSet D)) := by
    ext s : 1
    apply Subtype.ext
    change (barycentricMap g (lift s)).val = (face s).val
    rw [barycentricMap_val]
    change ((face s).val.image f).image g = _
    rw [Finset.image_image]
    exact Finset.image_id
  refine ⟨IsLowerSet.isOpen_iff_isLowerSet.mpr ?_,
    WithLowerSet.toLowerSet (singletonFace base), ?_⟩
  · rintro a b h ⟨t,ht,le⟩
    exact ⟨t,ht,le_trans h le⟩
  · have sub := barycentricMap_homotopic (hasseForest_map_nullhomotopic base paths acyclic g)
    rw [barycentricMap_const] at sub
    have hom := (Homotopic.refl into).hcomp sub
    rw [agrees] at hom
    exact hom

#print axioms categorical
end FiniteTopology.ChainIntervals.First
