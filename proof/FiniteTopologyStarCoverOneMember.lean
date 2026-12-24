module

public import FiniteTopologyStarCoverSlide

@[expose] public section

namespace FiniteTopology.StarCover
open Set Topology ContinuousMap ChainIntervals.First
universe u
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {P : Type u} [PartialOrder P]


/-- A map fixing a set gives the identity slide on its faces. -/
theorem old_slide {A : Set P} {g : P → P} {t : BarycentricSubdivision P}
    (fixes : ∀ p ∈ A, g p = p) (old : ∀ p ∈ t.val, p ∈ A) :
    WithLowerSet.toLowerSet t ∈ Slide A g := by
  intro a ha
  refine ⟨?_,fun b hb => ?_⟩
  · rw [fixes a (old a ha)]
    exact old a ha
  · rw [fixes a (old a ha),fixes b (old b hb)]
    exact ⟨barycentric_comparable t ha hb,barycentric_comparable t ha hb⟩

/-- It suffices that one induced categorical family contains x.
Lower closure of each member is needed only off x. -/
theorem one_member [Finite P] {k : Nat} (x : P) (A : Fin k → Set P)
    (cat : ∀ i, IsCategoricalOpen (InteriorFaces (A i)))
    (hit : ∃ i, x ∈ A i)
    (cover : ∀ p, p ≠ x → ∃ i, p ∈ A i)
    (lower : ∀ i p q, p ≠ x → q ≠ x → p ≤ q → q ∈ A i → p ∈ A i) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) k := by
  classical
  let f (i : Fin k) (p : P) := if p ∈ A i then p else x
  have fixed (i : Fin k) (p : P) (hp : p ∈ A i) : f i p = p := by
    exact ite_eq_left hp
  change HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision P)) k
  refine ⟨fun i => Slide (A i) (f i),fun i => slide_categorical (cat i) (f i),?_⟩
  intro s
  let t : BarycentricSubdivision P := s.ofLowerSet
  by_cases mark : x ∈ t.val
  · obtain ⟨i,hi⟩ := hit
    have into (p : P) (_ : p ∈ t.val) : f i p ∈ A i := by
      by_cases h : p ∈ A i
      · simpa only [f,ite_eq_left h] using h
      · simpa only [f,ite_eq_right h] using hi
    have only (p : P) (_ : p ∈ t.val) : f i p = p ∨ f i p = x := by
      by_cases h : p ∈ A i
      · exact Or.inl (fixed i p h)
      · exact Or.inr (ite_eq_right h)
    exact ⟨i,slide_one into (fun p hp => barycentric_comparable t mark hp) only⟩
  · have away (p : P) (hp : p ∈ t.val) : p ≠ x := fun e => mark (e ▸ hp)
    obtain ⟨q,greatest⟩ := t.val.exists_maximal t.property.1
    have hq : q ∈ t.val := greatest.prop
    obtain ⟨i,hi⟩ := cover q (away q hq)
    refine ⟨i,old_slide (t := t) (fixed i) ?_⟩
    intro p hp
    exact lower i p q (away p hp) (away q hq)
      ((barycentric_comparable t hp hq).elim id (greatest.le_of_ge hp)) hi

#print axioms old_slide
#print axioms one_member
end FiniteTopology.StarCover
