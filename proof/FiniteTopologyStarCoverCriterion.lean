module

public import FiniteTopologyStarCoverProjection
public import FiniteTopologyStarCoverInside

@[expose] public section

namespace FiniteTopology.StarCover
open Set Topology ContinuousMap ChainIntervals.First
universe u v
set_option autoImplicit false
set_option maxHeartbeats 2900000
variable {P : Type u} [PartialOrder P] {B : Type v} [PartialOrder B]

/-- An order for removing stars, leaving one star. Each step uses
only comparability on the original vertices. -/
inductive Reduction : Set P → Prop
  | one (p : P) : Reduction {p}
  | add {S : Set P} {z y : P} (tail : Reduction S) (keep : y ∈ S)
      (ok : Removable S z y) : Reduction (insert z S)

theorem collapse {S : Set P} (steps : Reduction S)
    {f : B →o BarycentricSubdivision P} (cover : Covered S f) :
    ∃ p : P, Relation.EqvGen (· ≤ ·) f (OrderHom.const B (singletonFace p)) := by
  induction steps generalizing f with
  | one p =>
    refine ⟨p,union_step ?_⟩
    intro i a ha b hb
    obtain ⟨q,hq,all⟩ := cover i
    have eq : b = p := Finset.mem_singleton.mp hb
    rw [eq,← Set.mem_singleton_iff.mp hq]
    exact Or.symm (all a ha)
  | add _ keep ok ih =>
    obtain ⟨g,path,smaller⟩ := reduce cover keep ok
    obtain ⟨p,ending⟩ := ih smaller
    exact ⟨p,.trans _ _ _ path ending⟩

def Stars (S : Set P) : Set (WithLowerSet (BarycentricSubdivision P)) :=
  {t | ∃ z ∈ S, Star z t.ofLowerSet}

theorem stars_categorical [Finite P] {S : Set P} (steps : Reduction S) :
    IsCategoricalOpen (Stars S) := by
  classical
  let D := BarycentricSubdivision P
  let _ : PartialOrder (WithLowerSet D) := inferInstanceAs (PartialOrder D)
  let _ : Finite (WithLowerSet D) := inferInstanceAs (Finite D)
  let W := Stars S
  let face : W →o D := ⟨fun s => s.val.ofLowerSet,fun _ _ h => h⟩
  obtain ⟨p,move⟩ := collapse (f := face) steps (fun i => i.property)
  refine ⟨Topology.IsLowerSet.isOpen_iff_isLowerSet.mpr ?_,
    WithLowerSet.toLowerSet (singletonFace p),?_⟩
  · intro a b le hb
    obtain ⟨z,hz,all⟩ := hb
    exact ⟨z,hz,fun u hu => all u (le hu)⟩
  · exact (Homotopic.refl (liftLowerSubspace W)).hcomp
      (lowerSet_homotopic_iff_eqvGen_le.mpr move)

/-- The core and the star centres may overlap. -/
theorem first_cover [Finite P] {D S : Set P}
    (core : ContractibleSpace (WithLowerSet D)) (steps : Reduction S)
    (outside : ∀ p, p ∉ D → p ∈ S) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2 := by
  change HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision P)) 2
  apply hasCategoricalOpenCover_two_iff.mpr
  refine ⟨InteriorFaces D,Stars S,inside_categorical core,stars_categorical steps,?_⟩
  apply Set.eq_univ_of_forall
  intro t
  by_cases all : ∀ p ∈ t.ofLowerSet.val, p ∈ D
  · exact Or.inl all
  push Not at all
  obtain ⟨p,hp,miss⟩ := all
  exact Or.inr ⟨p,outside p miss,fun q hq => barycentric_comparable t.ofLowerSet hp hq⟩

theorem weak_cover [Finite P] {x : P} (weak : IsWeakPoint x)
    {S : Set {z : P // z ≠ x}} (steps : Reduction S)
    (outside : ∀ p : {z : P // z ≠ x}, ¬ p.val ≤ x → ¬ x ≤ p.val → p ∈ S) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision {p : P // p ≠ x} 1)) 2 := by
  apply first_cover (link_core weak) steps
  intro p hp
  exact outside p (fun le => hp (Or.inl (lt_of_le_of_ne le p.property)))
    (fun le => hp (Or.inr (lt_of_le_of_ne le p.property.symm)))

#print axioms collapse
#print axioms stars_categorical
#print axioms first_cover
#print axioms weak_cover
end FiniteTopology.StarCover
