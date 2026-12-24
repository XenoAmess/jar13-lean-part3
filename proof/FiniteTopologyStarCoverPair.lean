module

public import FiniteTopologyStarCoverAssignment
public import FiniteTopologyStarCoverExtremes

@[expose] public section

namespace FiniteTopology.StarCover
open Set Topology
universe u
set_option autoImplicit false
set_option maxHeartbeats 2700000
variable {P : Type u} [PartialOrder P] [Finite P] {D : Set P} {u v : P}

/-- The second chart is allowed to omit two common neighbours,
one assigned to each of the two outside vertices. -/
theorem pair_anchors {a b c : P}
    (core : ContractibleSpace (WithLowerSet D))
    (out : ∀ z, z ∉ D → z = u ∨ z = v) (ne : u ≠ v)
    (ha : a ∈ D) (hb : b ∈ D) (cu : Near c u) (cv : Near c v)
    (hits : ∀ p, Near u p → Near v p → p = a ∨ p = b ∨ Near c p) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2 := by
  classical
  let f (z : P) := if z = u then a else b
  have fu : f u = a := ite_eq_left rfl
  have fv : f v = b := ite_eq_right (Ne.symm ne)
  apply split_cover (inside_categorical core) (cone_faces c) f
  · intro z hz
    rcases out z hz with rfl | rfl
    · exact fu.symm ▸ ha
    · exact fv.symm ▸ hb
  · intro z hz
    rcases out z hz with rfl | rfl
    · exact cu
    · exact cv
  · intro p hp z w hz hw
    have sep (hu : Claim D f p u) (hv : Claim D f p v) : False := by
      rcases hits p hu.2.1 hv.2.1 with eq | eq | near
      · exact hu.2.2 (fu.trans eq.symm)
      · exact hv.2.2 (fv.trans eq.symm)
      · exact hp near
    rcases out z hz.1 with rfl | rfl <;> rcases out w hw.1 with rfl | rfl
    · rfl
    · exact (sep hz hw).elim
    · exact (sep hw hz).elim
    · rfl

theorem pair_easy (core : ContractibleSpace (WithLowerSet D))
    (out : ∀ z, z ∉ D → z = u ∨ z = v) (path : (comparabilitySetoid P).r u v)
    (easy : Near u v ∨ ¬ ∃ p, Near u p ∧ Near v p) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2 := by
  apply first_cover core (S := {u,v}) _ (fun z hz => out z hz)
  apply Reduction.add (.one v) (y := v) (Set.mem_singleton v)
  rcases easy with near | none
  · refine Or.inl ⟨Or.symm near,?_⟩
    rintro p _ ⟨w,hw,wp⟩
    exact Set.mem_singleton_iff.mp hw ▸ wp
  · refine Or.inr ⟨path,?_⟩
    rintro p up ⟨w,hw,wp⟩
    exact none ⟨p,up,Set.mem_singleton_iff.mp hw ▸ wp⟩

#print axioms pair_anchors
#print axioms pair_easy
end FiniteTopology.StarCover
