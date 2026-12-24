module

public import FiniteTopologyFirstSubdivisionRestriction

@[expose] public section

namespace FiniteTopology.ChainIntervals.First
open Set Topology ContinuousMap
universe u v w
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {C : Type v} [PartialOrder C] {P : Type u} [PartialOrder P]
variable {B : Type w} [PartialOrder B]

/-- On the surviving faces an intermediate vertex assignment only
needs to preserve comparisons within each face. -/
noncomputable def local_faces (g : B →o BarycentricSubdivision C) (j : C → C)
    (ok : ∀ i, ∀ a ∈ (g i).val, ∀ b ∈ (g i).val, Compares (j a) (j b)) :
    B →o BarycentricSubdivision C := by
  classical
  refine ⟨fun i => ⟨(g i).val.image j, (g i).property.1.image _, ?_⟩, ?_⟩
  · intro x hx y hy _
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact ok i a ha b hb
  · exact fun _ _ h => Finset.image_subset_image (g.monotone h)

/-- Replace equality on the surviving vertices by two instances of
contiguity. Only the final return must be defined on the entire source. -/
theorem null_via_slides [Finite B] (m : C →o P)
    {U : Set (WithLowerSet (BarycentricSubdivision P))}
    (cat : IsCategoricalOpen U) {A : Set (BarycentricSubdivision C)}
    (maps : ∀ s ∈ A, WithLowerSet.toLowerSet (barycentricMap m s) ∈ U)
    (f : P → C) (ok : ∀ i j, i ≤ j → Compares (f i) (f j))
    {g : B →o BarycentricSubdivision C} {allowed : C → Prop}
    (within : Within A allowed g)
    (j : C → C)
    (single : ∀ a b, allowed a → allowed b → Compares a b → Compares (j a) (j b))
    (left : ∀ a b, allowed a → allowed b → Compares a b → Compares a (j b))
    (right : ∀ a b, allowed a → allowed b → Compares a b → Compares (j a) (f (m b))) :
    NullFaces g := by
  classical
  let h := (barycentricMap m).comp g
  let ret := onFaces f ok
  have same (i : B) (a : C) (ha : a ∈ (g i).val) (b : C) (hb : b ∈ (g i).val) :=
    single a b ((within i).2 a ha) ((within i).2 b hb) (barycentric_comparable (g i) ha hb)
  let mid := local_faces g j same
  have first : Relation.EqvGen (· ≤ ·) g mid := by
    apply union_step
    intro i a ha y hy
    change y ∈ (g i).val.image j at hy
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact left a b ((within i).2 a ha) ((within i).2 b hb) (barycentric_comparable (g i) ha hb)
  have second : Relation.EqvGen (· ≤ ·) mid (ret.comp h) := by
    apply union_step
    intro i z hz y hy
    change z ∈ (g i).val.image j at hz
    change y ∈ (barycentricMap m (g i)).val.image f at hy
    rw [barycentricMap_val, Finset.image_image] at hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact right a b ((within i).2 a ha) ((within i).2 b hb) (barycentric_comparable (g i) ha hb)
  have into (i : B) : WithLowerSet.toLowerSet (h i) ∈ U := by
    obtain ⟨s,hs,sub⟩ := (within i).1
    exact (IsLowerSet.isOpen_iff_isLowerSet.mp cat.1)
      ((barycentricMap m).monotone sub) (maps s hs)
  let access : C(WithLowerSet B, U) :=
    ⟨fun i => ⟨WithLowerSet.map h i,into i.ofLowerSet⟩,
      (WithLowerSet.map h).continuous.subtype_mk _⟩
  obtain ⟨_,p,hom⟩ := cat
  refine ⟨ret p.ofLowerSet, .trans _ _ _ first (.trans _ _ _ second ?_)⟩
  apply lowerSet_homotopic_iff_eqvGen_le.mp
  exact ((Homotopic.refl access).hcomp hom).hcomp (Homotopic.refl (WithLowerSet.map ret))

#print axioms local_faces
#print axioms null_via_slides
end FiniteTopology.ChainIntervals.First
