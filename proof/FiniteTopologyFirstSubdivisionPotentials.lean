module

public import FiniteTopologyFirstSubdivisionSpanForest

@[expose] public section

namespace FiniteTopology.ChainIntervals.First
open Set Topology SimpleGraph ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {C : Type v} [PartialOrder C]

noncomputable section
variable {P : Type u} [PartialOrder P]

theorem face_has_greatest (s : BarycentricSubdivision P) :
    ∃ x ∈ s.val, ∀ y ∈ s.val, y ≤ x := by
  obtain ⟨x, hx, maximal⟩ := s.val.exists_maximal s.property.1
  exact ⟨x, hx, fun y hy => (barycentric_comparable s hy hx).elim id
    (fun h => maximal hy h)⟩

/-- The greatest vertex of a nonempty chain, monotone under face inclusion. -/
def lastVertex : BarycentricSubdivision P →o P :=
  ⟨fun s => (face_has_greatest s).choose, fun s t st =>
    (face_has_greatest t).choose_spec.2 _ (st (face_has_greatest s).choose_spec.1)⟩

private theorem lastVertex_eq {s : BarycentricSubdivision P} {x : P}
    (hx : x ∈ s.val) (greatest : ∀ y ∈ s.val, y ≤ x) : lastVertex s = x :=
  (greatest _ (face_has_greatest s).choose_spec.1).antisymm
    ((face_has_greatest s).choose_spec.2 _ hx)

@[simp] theorem lastVertex_singleton (x : P) : lastVertex (singletonFace x) = x := by
  apply lastVertex_eq
  · simp [singletonFace]
  · simp [singletonFace]

theorem singleton_le {s : BarycentricSubdivision P} {x : P} (h : x ∈ s.val) :
    singletonFace x ≤ s := Finset.singleton_subset_iff.mpr h

theorem weight_in_chart [Finite P] {U : Set (WithLowerSet (BarycentricSubdivision P))}
    (categorical : IsCategoricalOpen U) (d : BinaryOneCocycle P) :
    ∃ f : P → ZMod 2, ∀ (s : BarycentricSubdivision P),
      WithLowerSet.toLowerSet s ∈ U → ∀ ⦃x y : P⦄, x ≤ y →
        x ∈ s.val → y ∈ s.val → d.weight x y = f x + f y := by
  obtain ⟨g, h⟩ := (d.pullback lastVertex).exact_on_categoricalOpen categorical
  refine ⟨fun x => g (singletonFace x), ?_⟩
  intro s hs x y xy hx hy
  have side {v : P} (hv : v ∈ s.val) :
      d.weight v (lastVertex s) = g (singletonFace v) + g s := by
    have sub := singleton_le hv
    have mem : WithLowerSet.toLowerSet (singletonFace v) ∈ U :=
      (IsLowerSet.isOpen_iff_isLowerSet.mp categorical.1) sub hs
    have t := h sub mem hs
    change d.weight (lastVertex (singletonFace v)) (lastVertex s) = _ at t
    rwa [lastVertex_singleton] at t
  have hmax := lastVertex.monotone (singleton_le hy)
  rw [lastVertex_singleton] at hmax
  have t := d.triangle xy hmax
  rw [side hx, side hy] at t
  have zero (z : ZMod 2) : z + z = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have eq := add_right_cancel (show d.weight x y + g (singletonFace y) + g s =
      g (singletonFace x) + g s from (add_assoc _ _ _).trans t)
  change d.weight x y = g (singletonFace x) + g (singletonFace y)
  rw [← eq, add_assoc, zero, add_zero]

/-- Exactness on one subdivided source chart fixes a single potential on
all vertices of the selected target faces. No dimension bound is used. -/
theorem pull [Finite P] (m : C →o P)
    (extension : ∀ c : BinaryOneCocycle C, ∃ d : BinaryOneCocycle P,
      ∀ x y, d.weight (m x) (m y) = c.weight x y)
    {U : Set (WithLowerSet (BarycentricSubdivision P))}
    (cat : IsCategoricalOpen U) {A : Set (BarycentricSubdivision C)}
    (mapped : ∀ s ∈ A, WithLowerSet.toLowerSet (barycentricMap m s) ∈ U) :
    Potentials A := by
  classical
  intro c
  obtain ⟨d, same⟩ := extension c
  obtain ⟨f, h⟩ := weight_in_chart cat d
  refine ⟨fun x => f (m x), ?_⟩
  rintro x y le ⟨s, hs, hx, hy⟩
  rw [← same]
  apply h _ (mapped s hs) (m.monotone le)
  · rw [barycentricMap_val]
    exact Finset.mem_image_of_mem _ hx
  · rw [barycentricMap_val]
    exact Finset.mem_image_of_mem _ hy

/-- A maximal chain in this class contains every point between two of
its vertices. This fact does not require the poset to be finite. -/
theorem saturated_max (line : LinearIntervals C)
    {A : Set (BarycentricSubdivision C)} (maximal : ∀ s ∈ A, IsMax s) :
    Saturated A := by
  classical
  intro s hs x y z hx hy xz zy
  have all (p : C) (hp : p ∈ s.val) : z ≤ p ∨ p ≤ z := by
    rcases barycentric_comparable s hx hp with left | left
    · rcases barycentric_comparable s hp hy with right | right
      · exact line xz zy left right
      · exact Or.inl (zy.trans right)
    · exact Or.inr (left.trans xz)
  let t : BarycentricSubdivision C :=
    ⟨insert z s.val, ⟨z, Finset.mem_insert_self _ _⟩, by
      intro a ha b hb _
      rcases Finset.mem_insert.mp ha with az | a_in
      · subst a
        rcases Finset.mem_insert.mp hb with bz | b_in
        · exact Or.inr bz.le
        · exact all _ b_in
      · rcases Finset.mem_insert.mp hb with bz | b_in
        · subst b
          exact (all _ a_in).symm
        · exact barycentric_comparable s a_in b_in⟩
  have ht : s ≤ t := Finset.subset_insert _ _
  exact (maximal s hs ht) (Finset.mem_insert_self z s.val)

end

#print axioms saturated_max
#print axioms face_has_greatest
#print axioms lastVertex_singleton
#print axioms singleton_le
#print axioms weight_in_chart
#print axioms pull
end FiniteTopology.ChainIntervals.First
