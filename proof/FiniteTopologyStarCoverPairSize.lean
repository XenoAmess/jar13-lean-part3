module

public import FiniteTopologyStarCoverPair

@[expose] public section

namespace FiniteTopology.StarCover
open Set Topology
universe u
set_option autoImplicit false
set_option maxHeartbeats 2700000
variable {P : Type u} [PartialOrder P] [Finite P] {D : Set P} {u v : P}

def Shared (u v p : P) : Prop := Near u p ∧ Near v p

/-- Every common neighbour has at least three incomparable rivals. -/
theorem pair_obstruction (core : ContractibleSpace (WithLowerSet D))
    (out : ∀ z, z ∉ D → z = u ∨ z = v) (path : (comparabilitySetoid P).r u v)
    (lost : ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2) :
    ¬ Near u v ∧ (∃ c, Shared u v c) ∧
    ∀ c a b, Shared u v c → Shared u v a → Shared u v b →
      ∃ p, Shared u v p ∧ p ≠ a ∧ p ≠ b ∧ ¬ Near c p := by
  classical
  have apart : ¬ Near u v := fun h => lost (pair_easy core out path (Or.inl h))
  have start : ∃ c, Shared u v c := by
    by_contra none
    exact lost (pair_easy core out path (Or.inr none))
  have inside (t : P) (h : Shared u v t) : t ∈ D := by
    by_contra miss
    rcases out t miss with eq | eq
    · exact apart (eq ▸ Or.symm h.2)
    · exact apart (eq ▸ h.1)
  have ne : u ≠ v := fun e => apart (Or.inl e.le)
  refine ⟨apart,start,?_⟩
  intro c a b hc ha hb
  by_contra bad
  apply lost
  apply pair_anchors core out ne (inside a ha) (inside b hb) (Or.symm hc.1) (Or.symm hc.2)
  intro p up vp
  by_cases pa : p = a
  · exact Or.inl pa
  by_cases pb : p = b
  · exact Or.inr (Or.inl pb)
  exact Or.inr (Or.inr (Classical.byContradiction fun h => bad ⟨p,⟨up,vp⟩,pa,pb,h⟩))

theorem pair_large (core : ContractibleSpace (WithLowerSet D))
    (out : ∀ z, z ∉ D → z = u ∨ z = v) (path : (comparabilitySetoid P).r u v)
    (lost : ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (F : Finset P) (sub : ¬ Near u v → ∀ p, Shared u v p → p ∈ F) :
    4 ≤ F.card := by
  classical
  obtain ⟨apart,⟨c,hc⟩,more⟩ := pair_obstruction core out path lost
  obtain ⟨a,ha,ac,_⟩ := more c c c hc hc hc
  obtain ⟨b,hb,ba,bc,_⟩ := more c a c hc ha hc
  obtain ⟨p,hp,pa,pb,far⟩ := more c a b hc ha hb
  have pc : p ≠ c := fun e => far (Or.inr e.le)
  have bound := Finset.card_le_card (show ({p,b,a,c} : Finset P) ⊆ F from by
    intro z hz
    apply sub apart
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption)
  simpa [pa,pb,pc,ba,bc,ac] using bound

theorem weak_pair_large {x : P} {y z : {t : P // t ≠ x}}
    (weak : IsWeakPoint x) (out : ∀ p, Outside x p → p = y ∨ p = z)
    (path : (comparabilitySetoid _).r y z)
    (lost : ¬ HasCategoricalOpenCover
      (WithLowerSet (IteratedSubdivision {t : P // t ≠ x} 1)) 2)
    (F : Finset {t : P // t ≠ x}) (sub : ¬ Near y z → ∀ p, Shared y z p → p ∈ F) :
    4 ≤ F.card := by
  apply pair_large (link_core weak) _ path lost F sub
  intro p hp
  exact out p ⟨fun le => hp (Or.inl (lt_of_le_of_ne le p.property)),
    fun le => hp (Or.inr (lt_of_le_of_ne le p.property.symm))⟩

#print axioms pair_obstruction
#print axioms pair_large
#print axioms weak_pair_large
end FiniteTopology.StarCover
