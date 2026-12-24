module

public import FiniteTopologyFirstSubdivisionLeaves
public import FiniteTopologyFirstSubdivisionFaceMaps

@[expose] public section

namespace FiniteTopology.ChainIntervals.First
open Set Topology SimpleGraph ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {C : Type v} [PartialOrder C]


variable {A : Set (BarycentricSubdivision C)} {T : Finset C}
variable {B : Type u} [PartialOrder B]

def Within (A : Set (BarycentricSubdivision C)) (P : C → Prop)
    (f : B →o BarycentricSubdivision C) : Prop :=
  ∀ i, (∃ s ∈ A, f i ≤ s) ∧ ∀ a ∈ (f i).val, P a

def NullFaces (f : B →o BarycentricSubdivision C) : Prop :=
  ∃ s, Relation.EqvGen (· ≤ ·) f (OrderHom.const B s)

variable [DecidableEq C]

theorem erase_map {x y : C} {f : B →o BarycentricSubdivision C}
    (within : Within A (· ∈ T) f)
    (ok : Compatible f x y) (ne : y ≠ x) (hy : y ∈ T)
    (fits : ∀ i, x ∈ (f i).val → ∃ s ∈ A, (∀ a ∈ (f i).val, a ≠ x → a ∈ s.val) ∧ y ∈ s.val) :
    Within A (· ∈ T.erase x) (moved ok) := by
  intro i
  constructor
  · obtain ⟨s,hs,sub⟩ := (within i).1
    by_cases hx : x ∈ (f i).val
    · obtain ⟨t,ht,it,yt⟩ := fits i hx
      refine ⟨t,ht,?_⟩
      intro a ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      by_cases e : b = x
      · simpa only [replaceAt,ite_eq_left e] using yt
      · simpa only [replaceAt,ite_eq_right e] using (show b ∈ t.val from it b hb e)
    · refine ⟨s,hs,?_⟩
      intro a ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      have h : b ≠ x := fun eq => hx (eq ▸ hb)
      simpa only [replaceAt,ite_eq_right h] using (show b ∈ s.val from sub hb)
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    by_cases e : b = x
    · simpa only [replaceAt,ite_eq_left e] using (Finset.mem_erase.mpr ⟨ne,hy⟩)
    · simpa only [replaceAt,ite_eq_right e] using
        (Finset.mem_erase.mpr ⟨e,(within i).2 b hb⟩)

theorem prune_map (maximal : ∀ s ∈ A, IsMax s) (intact : Unbroken A T)
    (paths : ∀ a b : C, (comparabilitySetoid C).r a b)
    {f : B →o BarycentricSubdivision C} (within : Within A (· ∈ T) f)
    {x : C} (hx : x ∈ T) (leaf : AtMostOne A T x) :
    NullFaces f ∨ ∃ g, Relation.EqvGen (· ≤ ·) f g ∧ Within A (· ∈ T.erase x) g := by
  classical
  by_cases more : ∃ i, ∃ y ∈ (f i).val, y ≠ x
  case neg =>
    left
    have eq : f = OrderHom.const B (singletonFace x) := by
      apply DFunLike.ext
      intro i
      apply Subtype.ext
      change (f i).val = {x}
      have same : ∀ z ∈ (f i).val, z = x :=
        fun z hz => Classical.byContradiction fun ne => more ⟨i,z,hz,ne⟩
      obtain ⟨z,hz⟩ := (f i).property.1
      ext a
      rw [Finset.mem_singleton]
      exact ⟨same a,fun e => (e.trans (same z hz).symm).symm ▸ hz⟩
    exact ⟨singletonFace x,by rw [eq]; exact .refl _⟩
  right
  obtain ⟨j,t,ht,tx⟩ := more
  by_cases adj : ∃ y ∈ T, StepEdge A x y
  · obtain ⟨y,hy,xy⟩ := adj
    have fits : ∀ i, x ∈ (f i).val → ∃ s ∈ A, (∀ a ∈ (f i).val, a ≠ x → a ∈ s.val) ∧ y ∈ s.val := by
      intro i hi
      obtain ⟨s,hs,sub⟩ := (within i).1
      by_cases extra : ∃ a ∈ (f i).val, a ≠ x
      · obtain ⟨a,ha,ne⟩ := extra
        obtain ⟨z,sz,hz,xz⟩ := leaf_neighbor maximal intact hx hs (sub hi)
          ((within i).2 a ha) (sub ha) ne
        exact ⟨s,hs,(fun _ h _ => sub h),leaf hz hy xz xy ▸ sz⟩
      · obtain ⟨u,hu,_,uy⟩ := xy.1
        refine ⟨u,hu,?_,uy⟩
        exact fun a ha ne => (extra ⟨a,ha,ne⟩).elim
    have ok : Compatible f x y := by
      intro i hi a ha ne
      obtain ⟨s,_,sub,sy⟩ := fits i hi
      exact barycentric_comparable s sy (sub a ha ne)
    have le : x ≤ y ∨ y ≤ x := xy.2.imp (fun h => h.lt.le) (fun h => h.lt.le)
    exact ⟨_,move_once ok le,erase_map within ok (step_ne xy).symm hy fits⟩
  · have same : ∀ i, x ∈ (f i).val → ∀ a ∈ (f i).val, a = x := by
      intro i hi a ha
      by_contra ne
      obtain ⟨s,hs,sub⟩ := (within i).1
      obtain ⟨y,_,hy,xy⟩ := leaf_neighbor maximal intact hx hs (sub hi)
        ((within i).2 a ha) (sub ha) ne
      exact adj ⟨y,hy,xy⟩
    have ok : ∀ y, Compatible f x y :=
      fun _ i hi a ha ne => (ne (same i hi a ha)).elim
    refine ⟨_,move_alone ok (paths x t),erase_map within (ok t) tx ((within j).2 t ht) ?_⟩
    intro i hi
    obtain ⟨u,hu,ut⟩ := (within j).1
    -- Only the new vertex survives on a singleton.
    exact ⟨u,hu,fun a ha ne => (ne (same i hi a ha)).elim,ut ht⟩

/-- It is enough to test restrictions of the chart whose used Hasse
graph has no leaves and no isolated points. The test works for any
finite target, independently of the number of levels. -/
theorem prune_to_rich (maximal : ∀ s ∈ A, IsMax s)
    (paths : ∀ a b : C, (comparabilitySetoid C).r a b)
    (test : ∀ R : Finset C, NoLeaf (StepEdge A) R →
      ∀ g : B →o BarycentricSubdivision C, Within A (· ∈ R) g → NullFaces g)
    (intact : Unbroken A T) {f : B →o BarycentricSubdivision C}
    (within : Within A (· ∈ T) f) : NullFaces f := by
  suffices H : ∀ n, ∀ R : Finset C, R.card = n → Unbroken A R →
      ∀ g : B →o BarycentricSubdivision C, Within A (· ∈ R) g → NullFaces g from
    H _ T rfl intact f within
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R size good g stays
    by_cases rich : NoLeaf (StepEdge A) R
    · exact test R rich g stays
    unfold NoLeaf at rich
    push Not at rich
    obtain ⟨x,hx,y,unique⟩ := rich
    have leaf : AtMostOne A R x := by
      intro u v hu hv xu xv
      exact (unique u hu xu).trans (unique v hv xv).symm
    rcases prune_map maximal good paths stays hx leaf with done | ⟨h,move,where'⟩
    · exact done
    have lt := (Finset.card_erase_lt_of_mem hx).trans_eq size
    obtain ⟨z,contract⟩ := ih _ lt _ rfl (erase_leaf maximal good hx leaf) h where'
    exact ⟨z,.trans _ _ _ move contract⟩

#print axioms erase_map
#print axioms prune_map
#print axioms prune_to_rich
end FiniteTopology.ChainIntervals.First
