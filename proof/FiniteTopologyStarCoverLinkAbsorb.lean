module

public import FiniteTopologyStarCoverSlide

@[expose] public section

namespace FiniteTopology.StarCover
open Set Topology ContinuousMap ChainIntervals.First
universe u
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {P : Type u} [PartialOrder P]


/-- Old faces and the part of a closed star whose old vertices
can be retained when moving its centre into the old open. -/
def LinkFaces (A : Set P) (x c : P) :
    Set (WithLowerSet (BarycentricSubdivision P)) :=
  {s | s ∈ InteriorFaces A ∨
    (Star x s.ofLowerSet ∧ ∀ a ∈ s.ofLowerSet.val, a ∈ A → Near x c ∧ Near c a)}

theorem link_lower {A : Set P} {x c : P} :
    IsOpen (LinkFaces A x c) := by
  let D := BarycentricSubdivision P
  let _ : PartialOrder (WithLowerSet D) := inferInstanceAs (PartialOrder D)
  apply IsLowerSet.isOpen_iff_isLowerSet.mpr
  intro t s le hs
  rcases hs with old | ⟨star,good⟩
  · exact Or.inl (fun a ha => old a (le ha))
  · exact Or.inr ⟨fun a ha => star a (le ha),fun a ha => good a (le ha)⟩

theorem link_absorb [Finite P] {A : Set P}
    (cat : IsCategoricalOpen (InteriorFaces A)) {x c : P}
    (out : x ∉ A) (inside : c ∈ A) (path : (comparabilitySetoid P).r x c) :
    IsCategoricalOpen (LinkFaces A x c) := by
  classical
  let D := BarycentricSubdivision P
  let _ : PartialOrder (WithLowerSet D) := inferInstanceAs (PartialOrder D)
  let _ : Finite (WithLowerSet D) := inferInstanceAs (Finite D)
  let W := LinkFaces A x c
  let face : W →o D := ⟨fun s => s.val.ofLowerSet,fun _ _ h => h⟩
  let g (a : P) := if a ∈ A then a else x
  have star (s : W) {b : P} (hb : b ∈ (face s).val) (nb : b ∉ A) :
      Star x (face s) ∧ ∀ a ∈ (face s).val, a ∈ A → Near x c ∧ Near c a := by
    rcases s.property with old | h
    · exact (nb (old b hb)).elim
    · exact h
  have cross (s : W) (a : P) (ha : a ∈ (face s).val) (b : P) (hb : b ∈ (face s).val) :
      a ≤ g b ∨ g b ≤ a := by
    by_cases h : b ∈ A
    · simpa only [g,ite_eq_left h] using barycentric_comparable (face s) ha hb
    · simpa only [g,ite_eq_right h] using Or.symm ((star s hb h).1 a ha)
  have comp (s : W) (a : P) (ha : a ∈ (face s).val) (b : P) (hb : b ∈ (face s).val) :
      g a ≤ g b ∨ g b ≤ g a := by
    by_cases h : a ∈ A
    · simpa only [g,ite_eq_left h] using cross s a ha b hb
    by_cases k : b ∈ A
    · simpa only [g,ite_eq_left k] using Or.symm (cross s b hb a ha)
    · simp [g,h,k]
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
  have kept (s : W) (a : P) (ha : a ∈ (lift s).val) (ne : a ≠ x) :
      a ∈ (face s).val ∧ a ∈ A := by
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    by_cases h : b ∈ A
    · simpa only [g,ite_eq_left h] using And.intro hb h
    · exact (ne (ite_eq_right h)).elim
  have both (s : W) (hx : x ∈ (lift s).val) (a : P) (ha : a ∈ (lift s).val)
      (ne : a ≠ x) : Near x c ∧ Near c a := by
    obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp hx
    have nb : b ∉ A := by
      intro h
      have e : b = x := (show g b = b from ite_eq_left h).symm.trans eq
      exact out (e ▸ h)
    exact (star s hb nb).2 a (kept s a ha ne).1 (kept s a ha ne).2
  have ok : Compatible lift x c := fun s hx a ha ne => (both s hx a ha ne).2
  have second : Relation.EqvGen (· ≤ ·) lift (moved ok) := by
    by_cases adj : Near x c
    · exact move_once ok adj
    · have alone : ∀ y, Compatible lift x y := by
        intro y s hx a ha ne
        exact (adj (both s hx a ha ne).1).elim
      exact move_alone alone path
  let toFaces := (WithLowerSet.map (moved ok)).comp (liftLowerSubspace W)
  have lands (s : W) : toFaces s ∈ InteriorFaces A := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    by_cases h : a = x
    · simpa only [replaceAt,ite_eq_left h] using inside
    · simpa only [replaceAt,ite_eq_right h] using (kept s a ha h).2
  let target : C(W,InteriorFaces A) := ⟨fun s => ⟨toFaces s,lands s⟩,
    toFaces.continuous.subtype_mk lands⟩
  obtain ⟨_,p,hom⟩ := cat
  refine ⟨link_lower,p,?_⟩
  have chain : Relation.EqvGen (· ≤ ·) face (moved ok) := .trans _ _ _ move second
  have shift := (Homotopic.refl (liftLowerSubspace W)).hcomp
    (lowerSet_homotopic_iff_eqvGen_le.mpr chain)
  exact shift.trans ((Homotopic.refl target).hcomp hom)

#print axioms link_lower
#print axioms link_absorb
end FiniteTopology.StarCover
