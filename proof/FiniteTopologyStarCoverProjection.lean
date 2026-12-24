module

public import FiniteTopologyFirstSubdivisionFaceMaps

@[expose] public section

namespace FiniteTopology.StarCover
open ChainIntervals.First
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {P : Type u} [PartialOrder P] {B : Type v} [PartialOrder B]

def Near (z p : P) : Prop := z ≤ p ∨ p ≤ z

def Star (z : P) (t : BarycentricSubdivision P) : Prop :=
  ∀ p ∈ t.val, Near z p

def Meets (S : Set P) (p : P) : Prop := ∃ y ∈ S, Near y p

def Covered (S : Set P) (f : B →o BarycentricSubdivision P) : Prop :=
  ∀ i, ∃ z ∈ S, Star z (f i)

/-- An overlapping star may be removed if it can be joined to y and
all the shared vertices lie in the star of y. A disjoint star only
needs a path from its centre to y. -/
def Removable (S : Set P) (z y : P) : Prop :=
  (Near y z ∧ ∀ p, Near z p → Meets S p → Near y p) ∨
  ((comparabilitySetoid P).r z y ∧ ∀ p, Near z p → ¬ Meets S p)

/-- A simultaneous change of all vertices outside the surviving stars.
Each face outside them contracts towards z. -/
theorem project {S : Set P} {z : P} {f : B →o BarycentricSubdivision P}
    (cover : Covered (insert z S) f) :
    ∃ g : B →o BarycentricSubdivision P, Relation.EqvGen (· ≤ ·) f g ∧
      ∀ i, (∃ y ∈ S, Star y (g i)) ∨
        ∀ p ∈ (g i).val, p = z ∨ (Near z p ∧ Meets S p) := by
  classical
  let send (a : P) := if Meets S a then a else z
  have inside {i : B} {a : P} (ha : a ∈ (f i).val) (out : ¬ Meets S a) :
      Star z (f i) := by
    obtain ⟨y,hy,all⟩ := cover i
    rcases Set.mem_insert_iff.mp hy with rfl | mem
    · exact all
    · exact (out ⟨y,mem,all a ha⟩).elim
  have cross (i : B) (a : P) (ha : a ∈ (f i).val) (b : P) (hb : b ∈ (f i).val) :
      a ≤ send b ∨ send b ≤ a := by
    by_cases ok : Meets S b
    · simpa only [send,ite_eq_left ok] using barycentric_comparable (f i) ha hb
    rw [show send b = z from ite_eq_right ok]
    exact Or.symm (inside hb ok a ha)
  have paired (i : B) (a : P) (ha : a ∈ (f i).val) (b : P) (hb : b ∈ (f i).val) :
      send a ≤ send b ∨ send b ≤ send a := by
    by_cases ok : Meets S a
    · rw [show send a = a from ite_eq_left ok]
      exact cross i a ha b hb
    rw [show send a = z from ite_eq_right ok]
    by_cases yes : Meets S b
    · rw [show send b = b from ite_eq_left yes]
      exact inside ha ok b hb
    · rw [show send b = z from ite_eq_right yes]
      exact Or.inl le_rfl
  let g : B →o BarycentricSubdivision P := by
    refine ⟨fun i => ⟨(f i).val.image send,(f i).property.1.image _,?_⟩,?_⟩
    · intro a ha b hb _
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
      exact paired _ u hu v hv
    · exact fun _ _ le => Finset.image_subset_image (f.monotone le)
  refine ⟨g,union_step ?_,?_⟩
  · intro i a ha b hb
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    exact cross i a ha v hv
  intro i
  obtain ⟨y,hy,all⟩ := cover i
  rcases Set.mem_insert_iff.mp hy with rfl | mem
  · right
    intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    by_cases inS : Meets S a
    · rw [show send a = a from ite_eq_left inS]
      exact Or.inr ⟨all a ha,inS⟩
    · exact Or.inl (ite_eq_right inS)
  · left
    refine ⟨y,mem,?_⟩
    intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    rw [show send a = a from ite_eq_left (show Meets S a from ⟨y,mem,all a ha⟩)]
    exact all a ha

theorem reduce {S : Set P} {z y : P} {f : B →o BarycentricSubdivision P}
    (cover : Covered (insert z S) f) (hy : y ∈ S) (step : Removable S z y) :
    ∃ g : B →o BarycentricSubdivision P, Relation.EqvGen (· ≤ ·) f g ∧ Covered S g := by
  classical
  obtain ⟨g,motion,cases⟩ := project cover
  rcases step with ⟨yz,common⟩ | ⟨path,apart⟩
  · refine ⟨g,motion,fun i => ?_⟩
    rcases cases i with ok | rest
    · exact ok
    · exact ⟨y,hy,fun p hp => (rest p hp).elim
        (fun e => e.symm ▸ yz) (fun h => common p h.1 h.2)⟩
  have alone (i : B) (hz : z ∈ (g i).val) (p : P) (hp : p ∈ (g i).val) : p = z := by
    rcases cases i with ⟨t,ht,star⟩ | rest
    · exact (apart z (Or.inl le_rfl) ⟨t,ht,star z hz⟩).elim
    · exact (rest p hp).resolve_right (fun h => apart p h.1 h.2)
  have ok (q : P) : Compatible g z q :=
    fun i hz p hp ne => (ne (alone i hz p hp)).elim
  refine ⟨moved (ok y),.trans _ _ _ motion (move_alone ok path),?_⟩
  intro i
  rcases cases i with ⟨t,ht,star⟩ | rest
  · refine ⟨t,ht,?_⟩
    intro p hp
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    have uz : u ≠ z := fun eq => apart z (Or.inl le_rfl) ⟨t,ht,eq ▸ star u hu⟩
    simpa only [replaceAt,ite_eq_right uz] using star u hu
  · refine ⟨y,hy,?_⟩
    intro p hp
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    have uz := (rest u hu).resolve_right (fun h => apart u h.1 h.2)
    rw [show replaceAt z y u = y from ite_eq_left uz]
    exact Or.inl le_rfl

#print axioms project
#print axioms reduce
end FiniteTopology.StarCover
