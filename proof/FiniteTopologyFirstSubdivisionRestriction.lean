module

public import FiniteTopologyFirstSubdivisionProjection
public import FiniteTopologyFirstSubdivisionPrune

@[expose] public section

namespace FiniteTopology.ChainIntervals.First
open Set Topology SimpleGraph ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {C : Type v} [PartialOrder C]


open ContinuousMap
variable {P : Type u} [PartialOrder P]

/-- Comparability is sufficient for the induced map on nonempty chains. -/
noncomputable def onFaces (f : P → C) (ok : ∀ i j, i ≤ j → Compares (f i) (f j)) :
    BarycentricSubdivision P →o BarycentricSubdivision C := by
  classical
  refine ⟨fun s => ⟨s.val.image f, s.property.1.image _, ?_⟩, ?_⟩
  · intro x hx y hy _
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    rcases barycentric_comparable s ha hb with le | ge
    · exact ok a b le
    · exact Or.symm (ok b a ge)
  · exact fun _ _ h => Finset.image_subset_image h

/-- A chart in the source contracts any family of faces on which
the return map fixes all vertices. -/
theorem null_inside {B : Type*} [PartialOrder B] [Finite B]
    (m : C →o P) {U : Set (WithLowerSet (BarycentricSubdivision P))}
    (cat : IsCategoricalOpen U) {A : Set (BarycentricSubdivision C)}
    (maps : ∀ s ∈ A, WithLowerSet.toLowerSet (barycentricMap m s) ∈ U)
    (f : P → C) (ok : ∀ i j, i ≤ j → Compares (f i) (f j))
    {g : B →o BarycentricSubdivision C}
    (within : Within A (fun a => f (m a) = a) g) :
    NullFaces g := by
  classical
  let h := (barycentricMap m).comp g
  let ret := onFaces f ok
  have back : ret.comp h = g := by
    apply DFunLike.ext
    intro i
    apply Subtype.ext
    change (barycentricMap m (g i)).val.image f = (g i).val
    rw [barycentricMap_val, Finset.image_image]
    exact Finset.image_congr (show ∀ a ∈ (g i).val, (f ∘ m) a = id a from
      (within i).2) |>.trans Finset.image_id
  have into (i : B) : WithLowerSet.toLowerSet (h i) ∈ U := by
    obtain ⟨s,hs,sub⟩ := (within i).1
    exact (IsLowerSet.isOpen_iff_isLowerSet.mp cat.1)
      ((barycentricMap m).monotone sub) (maps s hs)
  let access : C(WithLowerSet B, U) :=
    ⟨fun i => ⟨WithLowerSet.map h i,into i.ofLowerSet⟩,
      (WithLowerSet.map h).continuous.subtype_mk _⟩
  obtain ⟨_,p,hom⟩ := cat
  refine ⟨ret p.ofLowerSet,lowerSet_homotopic_iff_eqvGen_le.mp ?_⟩
  rw [← back]
  exact ((Homotopic.refl access).hcomp hom).hcomp (Homotopic.refl (WithLowerSet.map ret))

/-- A family of maximal chains with exact potentials contracts if
the vertices with common bounds can be fixed by a return map. -/
theorem categorical_pair [Finite C] (paths : ∀ a b : C, (comparabilitySetoid C).r a b)
    {r s : C} (middle : Middles r s) (m : C →o P)
    {U : Set (WithLowerSet (BarycentricSubdivision P))} (cat : IsCategoricalOpen U)
    {A : Set (BarycentricSubdivision C)} (maximal : ∀ t ∈ A, IsMax t) (pot : Potentials A)
    (maps : ∀ t ∈ A, WithLowerSet.toLowerSet (barycentricMap m t) ∈ U)
    (f : P → C) (ok : ∀ i j, i ≤ j → Compares (f i) (f j))
    (fixes : ∀ y, Common r s y → f (m y) = y) :
    IsCategoricalOpen (chart A) := by
  classical
  let D := BarycentricSubdivision C
  let : PartialOrder (WithLowerSet D) := inferInstanceAs (PartialOrder D)
  let : Finite (WithLowerSet D) := inferInstanceAs (Finite D)
  let W := chart A
  let g : W →o D := ⟨fun i => i.val.ofLowerSet, fun _ _ h => h⟩
  let : Fintype C := Fintype.ofFinite _
  have start : Within A (· ∈ (Finset.univ : Finset C)) g :=
    fun i => ⟨i.property,fun _ _ => Finset.mem_univ _⟩
  have intact : Unbroken A (Finset.univ : Finset C) := by
    intro t ht x y z _ _ _ _ _ _ _
    exact Finset.mem_univ _
  have null : NullFaces g := by
    refine prune_to_rich maximal paths ?_ intact start
    intro R rich j within
    apply null_inside m cat maps f ok
    exact fun i => ⟨(within i).1,fun a ha => fixes a
      (leaf_free_common middle pot rich a ((within i).2 a ha))⟩
  obtain ⟨z,h⟩ := null
  refine ⟨IsLowerSet.isOpen_iff_isLowerSet.mpr ?_,WithLowerSet.toLowerSet z,?_⟩
  · rintro i j le ⟨t,ht,incl⟩
    exact ⟨t,ht,le.trans incl⟩
  · exact (Homotopic.refl (liftLowerSubspace W)).hcomp (lowerSet_homotopic_iff_eqvGen_le.mpr h)

#print axioms null_inside
#print axioms categorical_pair
end FiniteTopology.ChainIntervals.First
