module

public import FiniteTopologyStarCoverPairSize
import all FiniteTopologySmallLSSubdivisionMonotone

@[expose] public section

namespace FiniteTopology.StarCover
open Set Topology
universe u
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {P : Type u} [PartialOrder P] [Finite P] {D : Set P} {u v : P}

theorem lift_open {U : Set (WithLowerSet P)} (cat : IsCategoricalOpen U) :
    IsCategoricalOpen (InteriorFaces {p : P | WithLowerSet.toLowerSet p ∈ U}) :=
  facesInside_categorical cat

theorem pair_target {a b : P} {T : Set P}
    (core : ContractibleSpace (WithLowerSet D))
    (out : ∀ z, z ∉ D → z = u ∨ z = v) (ne : u ≠ v)
    (ha : a ∈ D) (hb : b ∈ D) (cu : u ∈ T) (cv : v ∈ T)
    (cat : IsCategoricalOpen (InteriorFaces T))
    (hits : ∀ p, Near u p → Near v p → p = a ∨ p = b ∨ p ∈ T) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2 := by
  classical
  let f (z : P) := if z = u then a else b
  have fu : f u = a := ite_eq_left rfl
  have fv : f v = b := ite_eq_right (Ne.symm ne)
  apply split_cover (inside_categorical core) cat f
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


/-- A categorical target through both exterior vertices must miss at
least three of their common neighbours. -/
theorem target_gap {T : Set P}
    (core : ContractibleSpace (WithLowerSet D))
    (out : ∀ z, z ∉ D → z = u ∨ z = v)
    (apart : ¬ Near u v)
    (lost : ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (cat : IsCategoricalOpen (InteriorFaces T)) (hu : u ∈ T) (hv : v ∈ T) :
    ∃ p q r, Shared u v p ∧ Shared u v q ∧ Shared u v r ∧
      p ∉ T ∧ q ∉ T ∧ r ∉ T ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  classical
  have inside (p : P) (hp : Shared u v p) : p ∈ D := by
    by_contra miss
    rcases out p miss with eq | eq
    · exact apart (eq ▸ Or.symm hp.2)
    · exact apart (eq ▸ hp.1)
  have ne : u ≠ v := fun eq => apart (Or.inl eq.le)
  have more (a b : P) (ha : a ∈ D) (hb : b ∈ D) :
      ∃ p, Shared u v p ∧ p ∉ T ∧ p ≠ a ∧ p ≠ b := by
    by_contra none
    apply lost
    apply pair_target core out ne ha hb hu hv cat
    intro p up vp
    by_cases pa : p = a
    · exact Or.inl pa
    by_cases pb : p = b
    · exact Or.inr (Or.inl pb)
    exact Or.inr (Or.inr (Classical.byContradiction fun miss =>
      none ⟨p,⟨up,vp⟩,miss,pa,pb⟩))
  obtain ⟨a,_⟩ := (contractible_iff_id_nullhomotopic _).mp core
  have ha := a.ofLowerSet.property
  obtain ⟨p,hp,pt,_,_⟩ := more _ _ ha ha
  obtain ⟨q,hq,qt,qp,_⟩ := more _ _ (inside p hp) ha
  obtain ⟨r,hr,rt,rp,rq⟩ := more _ _ (inside p hp) (inside q hq)
  exact ⟨p,q,r,hp,hq,hr,pt,qt,rt,qp.symm,rp.symm,rq.symm⟩

#print axioms lift_open
#print axioms pair_target
#print axioms target_gap
end FiniteTopology.StarCover
