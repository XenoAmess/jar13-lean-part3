module

public import FiniteTopologyFirstSubdivisionTransfer

@[expose] public section

namespace FiniteTopology.ChainIntervals.First
open Set Topology SimpleGraph ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {C : Type v} [PartialOrder C]


variable {B : Type u} [PartialOrder B]

/-- Two maps may be changed in one step if the two image faces
belong to a common simplex at each argument. -/
theorem union_step {f g : B →o BarycentricSubdivision C}
    (cross : ∀ i, ∀ a ∈ (f i).val, ∀ b ∈ (g i).val, a ≤ b ∨ b ≤ a) :
    Relation.EqvGen (· ≤ ·) f g := by
  classical
  let h : B →o BarycentricSubdivision C := by
    refine ⟨fun i => ⟨(f i).val ∪ (g i).val, ?_, ?_⟩, ?_⟩
    · obtain ⟨a,ha⟩ := (f i).property.1
      exact ⟨a,Finset.mem_union_left _ ha⟩
    · intro a ha b hb _
      rcases Finset.mem_union.mp ha with af | ag <;> rcases Finset.mem_union.mp hb with bf | bg
      · exact barycentric_comparable (f i) af bf
      · exact cross i a af b bg
      · exact (cross i b bf a ag).symm
      · exact barycentric_comparable (g i) ag bg
    · intro i j ij a ha
      exact Finset.mem_union.mpr ((Finset.mem_union.mp ha).imp (fun h => f.monotone ij h) (fun h => g.monotone ij h))
  have hf : f ≤ h := fun _ _ ha => Finset.mem_union_left _ ha
  have hg : g ≤ h := fun _ _ ha => Finset.mem_union_right _ ha
  exact .trans _ _ _ (.rel _ _ hf) (.symm _ _ (.rel _ _ hg))

variable [DecidableEq C]

def replaceAt (x y a : C) : C := if a = x then y else a

def Compatible (f : B →o BarycentricSubdivision C) (x y : C) : Prop :=
  ∀ i, x ∈ (f i).val → ∀ a ∈ (f i).val, a ≠ x → y ≤ a ∨ a ≤ y

theorem replace_comparable {f : B →o BarycentricSubdivision C} {x y z : C}
    (hy : Compatible f x y) (hz : Compatible f x z) (yz : y ≤ z ∨ z ≤ y)
    (i : B) {a b : C} (ha : a ∈ (f i).val) (hb : b ∈ (f i).val) :
    replaceAt x y a ≤ replaceAt x z b ∨ replaceAt x z b ≤ replaceAt x y a := by
  by_cases e : a = x
  · subst a
    by_cases k : b = x
    · simpa only [replaceAt, ite_true, ite_eq_left k] using yz
    · simpa only [replaceAt, ite_true, ite_eq_right k] using hy i ha b hb k
  · by_cases k : b = x
    · subst b
      simpa only [replaceAt, ite_true, ite_eq_right e] using (hz i hb a ha e).symm
    · simpa only [replaceAt, ite_eq_right e, ite_eq_right k] using barycentric_comparable (f i) ha hb

def moved {f : B →o BarycentricSubdivision C} {x y : C} (hy : Compatible f x y) :
    B →o BarycentricSubdivision C := by
  refine ⟨fun i => ⟨(f i).val.image (replaceAt x y), (f i).property.1.image _, ?_⟩, ?_⟩
  · intro a ha b hb _
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
    exact replace_comparable hy hy (Or.inl le_rfl) i hp hq
  · exact fun _ _ h => Finset.image_subset_image (f.monotone h)

theorem moved_step {f : B →o BarycentricSubdivision C} {x y z : C}
    (hy : Compatible f x y) (hz : Compatible f x z) (yz : y ≤ z ∨ z ≤ y) :
    Relation.EqvGen (· ≤ ·) (moved hy) (moved hz) := by
  apply union_step
  intro i a ha b hb
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
  exact replace_comparable hy hz yz i hp hq

theorem move_once {f : B →o BarycentricSubdivision C} {x y : C}
    (hy : Compatible f x y) (xy : x ≤ y ∨ y ≤ x) :
    Relation.EqvGen (· ≤ ·) f (moved hy) := by
  apply union_step
  intro i a ha b hb
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
  by_cases e : q = x
  · subst q
    by_cases k : a = x
    · subst a
      simpa only [replaceAt,ite_true] using xy
    · simpa only [replaceAt,ite_true] using (hy i hq a ha k).symm
  · simpa only [replaceAt,ite_eq_right e] using barycentric_comparable (f i) ha hq

theorem move_alone {f : B →o BarycentricSubdivision C} {x : C}
    (ok : ∀ y, Compatible f x y) {y : C}
    (path : (comparabilitySetoid C).r x y) :
    Relation.EqvGen (· ≤ ·) f (moved (ok y)) := by
  induction path with
  | refl => exact move_once (ok x) (Or.inl le_rfl)
  | @tail p q _ h ih => exact .trans _ _ _ ih (moved_step (ok p) (ok q) h)

#print axioms union_step
#print axioms replace_comparable
#print axioms moved_step
#print axioms move_once
#print axioms move_alone
end FiniteTopology.ChainIntervals.First
