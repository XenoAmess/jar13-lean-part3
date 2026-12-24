module

public import FiniteTopologyStarCoverSlide

@[expose] public section

namespace FiniteTopology.StarCover
open Set Topology
universe u
set_option autoImplicit false
set_option maxHeartbeats 2900000
variable {P : Type u} [PartialOrder P]

/-- An outside vertex z claims p on the second chart if a chain
through z could contain p while missing the prescribed vertex a z. -/
def Claim (D : Set P) (a : P → P) (p z : P) : Prop :=
  z ∉ D ∧ Near z p ∧ a z ≠ p

theorem split_map {D T : Set P} (a : P → P)
    (within : ∀ z, z ∉ D → z ∈ T)
    (unique : ∀ p, p ∉ T → ∀ z w, Claim D a p z → Claim D a p w → z = w) :
    ∃ g : P → P, ∀ p z, Claim D a p z → g p ∈ T ∧ (g p = p ∨ g p = z) := by
  classical
  have atVertex (p : P) : ∃ q, ∀ z, Claim D a p z → q ∈ T ∧ (q = p ∨ q = z) := by
    by_cases ok : p ∈ T
    · exact ⟨p,fun _ _ => ⟨ok,Or.inl rfl⟩⟩
    by_cases active : ∃ z, Claim D a p z
    · obtain ⟨z,hz⟩ := active
      exact ⟨z,fun w hw => ⟨within z hz.1,Or.inr (unique p ok z w hz hw)⟩⟩
    · exact ⟨p,fun w hw => (active ⟨w,hw⟩).elim⟩
  choose g hg using atVertex
  exact ⟨g,hg⟩

/-- Split each outside star according to the presence of its anchor.
Both target families may be arbitrary categorical induced subcomplexes. -/
theorem split_cover [Finite P] {D T : Set P}
    (left : IsCategoricalOpen (InteriorFaces D))
    (right : IsCategoricalOpen (InteriorFaces T))
    (a : P → P) (anchor : ∀ z, z ∉ D → a z ∈ D)
    (within : ∀ z, z ∉ D → z ∈ T)
    (unique : ∀ p, p ∉ T → ∀ z w, Claim D a p z → Claim D a p w → z = w) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2 := by
  classical
  let f (p : P) := if p ∈ D then p else a p
  have into (p : P) : f p ∈ D := by
    by_cases h : p ∈ D
    · simpa only [f,ite_eq_left h] using h
    · simpa only [f,ite_eq_right h] using anchor p h
  obtain ⟨g,hg⟩ := split_map a within unique
  change HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision P)) 2
  apply hasCategoricalOpenCover_two_iff.mpr
  refine ⟨Slide D f,Slide T g,slide_categorical left f,slide_categorical right g,?_⟩
  apply Set.eq_univ_of_forall
  intro s
  let t : BarycentricSubdivision P := s.ofLowerSet
  by_cases all : ∀ p ∈ t.val, p ∉ D → a p ∈ t.val
  · have stay (p : P) (hp : p ∈ t.val) : f p ∈ t.val := by
      by_cases h : p ∈ D
      · simpa only [f,ite_eq_left h] using hp
      · simpa only [f,ite_eq_right h] using all p hp h
    left
    intro p hp
    refine ⟨into p,fun q hq => ?_⟩
    exact ⟨barycentric_comparable t hp (stay q hq),
      barycentric_comparable t (stay p hp) (stay q hq)⟩
  · push Not at all
    obtain ⟨z,hz,out,missing⟩ := all
    have hit : Star z t := fun p hp => barycentric_comparable t hz hp
    have moves (p : P) (hp : p ∈ t.val) : g p ∈ T ∧ (g p = p ∨ g p = z) :=
      hg p z ⟨out,hit p hp,fun eq => missing (eq.symm ▸ hp)⟩
    exact Or.inr (slide_one (fun p hp => (moves p hp).1) hit (fun p hp => (moves p hp).2))

#print axioms split_map
#print axioms split_cover
end FiniteTopology.StarCover
