module

public import FiniteTopologyStarCoverCriterion

@[expose] public section

namespace FiniteTopology.StarCover
open Set Topology ContinuousMap ChainIntervals.First
universe u
set_option autoImplicit false
set_option maxHeartbeats 2700000
variable {P : Type u} [PartialOrder P]

def Slide (A : Set P) (g : P → P) : Set (WithLowerSet (BarycentricSubdivision P)) :=
  {t | ∀ a ∈ t.ofLowerSet.val, g a ∈ A ∧
    ∀ b ∈ t.ofLowerSet.val, Near a (g b) ∧ Near (g a) (g b)}

theorem slide_categorical [Finite P] {A : Set P}
    (cat : IsCategoricalOpen (InteriorFaces A)) (g : P → P) :
    IsCategoricalOpen (Slide A g) := by
  classical
  let D := BarycentricSubdivision P
  let _ : PartialOrder (WithLowerSet D) := inferInstanceAs (PartialOrder D)
  let _ : Finite (WithLowerSet D) := inferInstanceAs (Finite D)
  let W := Slide A g
  let face : W →o D := ⟨fun s => s.val.ofLowerSet,fun _ _ h => h⟩
  have comp (s : W) (a : P) (ha : a ∈ (face s).val) (b : P) (hb : b ∈ (face s).val) :
      g a ≤ g b ∨ g b ≤ g a := ((s.property a ha).2 b hb).2
  have cross (s : W) (a : P) (ha : a ∈ (face s).val) (b : P) (hb : b ∈ (face s).val) :
      a ≤ g b ∨ g b ≤ a := ((s.property a ha).2 b hb).1
  let lift : W →o D := by
    refine ⟨fun s => ⟨(face s).val.image g,(face s).property.1.image _,?_⟩,?_⟩
    · intro a ha b hb _
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
      exact comp s i hi j hj
    · intro a b le
      exact Finset.image_subset_image (face.monotone le)
  have move : Relation.EqvGen (· ≤ ·) face lift := by
    apply union_step
    intro s a ha b hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    exact cross s a ha i hi
  let toFaces := (WithLowerSet.map lift).comp (liftLowerSubspace W)
  have lands (s : W) : toFaces s ∈ InteriorFaces A := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    exact (s.property a ha).1
  let target : C(W,InteriorFaces A) := ⟨fun s => ⟨toFaces s,lands s⟩,
    toFaces.continuous.subtype_mk lands⟩
  obtain ⟨_,p,hom⟩ := cat
  refine ⟨IsLowerSet.isOpen_iff_isLowerSet.mpr ?_,p,?_⟩
  · intro t s le hs a ha
    exact ⟨(hs a (le ha)).1,fun b hb => (hs a (le ha)).2 b (le hb)⟩
  · have shift := (Homotopic.refl (liftLowerSubspace W)).hcomp
      (lowerSet_homotopic_iff_eqvGen_le.mpr move)
    exact shift.trans ((Homotopic.refl target).hcomp hom)


theorem slide_one {A : Set P} {g : P → P} {t : BarycentricSubdivision P} {z : P}
    (into : ∀ a ∈ t.val, g a ∈ A) (star : Star z t)
    (only : ∀ a ∈ t.val, g a = a ∨ g a = z) :
    WithLowerSet.toLowerSet t ∈ Slide A g := by
  intro a ha
  refine ⟨into a ha,fun b hb => ?_⟩
  have cross : Near a (g b) := by
    rcases only b hb with same | new
    · rw [same]
      exact barycentric_comparable t ha hb
    · rw [new]
      exact Or.symm (star a ha)
  refine ⟨cross,?_⟩
  rcases only a ha with same | new
  · rw [same];exact cross
  rw [new]
  rcases only b hb with same | new
  · rw [same];exact star b hb
  · rw [new];exact Or.inl le_rfl

theorem cone_faces [Finite P] (c : P) :
    IsCategoricalOpen (InteriorFaces {p | Near c p}) := by
  have eq : InteriorFaces {p | Near c p} = Stars ({c} : Set P) := by
    ext s
    constructor
    · exact fun h => ⟨c,rfl,h⟩
    · rintro ⟨z,hz,h⟩
      exact Set.mem_singleton_iff.mp hz ▸ h
  rw [eq]
  exact stars_categorical (.one c)

#print axioms slide_categorical
#print axioms slide_one
#print axioms cone_faces
end FiniteTopology.StarCover
