module

public import FiniteTopologyFirstSubdivisionPotentials
public import FiniteTopologyFirstSubdivisionForestChart

@[expose] public section

namespace FiniteTopology.ChainIntervals.First
open Set Topology SimpleGraph ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {C : Type v} [PartialOrder C]

/-- The Hasse graph used in the criterion has precisely the edges
traversed by a selected chain. -/
theorem span_cover_iff {A : Set (BarycentricSubdivision C)} (sat : Saturated A)
    {line : LinearIntervals C} {x y : Span A line} :
    x ⋖ y ↔ x.pt ⋖ y.pt ∧ Used A x.pt y.pt := by
  refine ⟨cover, ?_⟩
  rintro ⟨edge, s, hs, hx, hy⟩
  have step : x ≤ y := along sat line hs hx hy edge.lt.le
  refine ⟨lt_of_le_of_ne step (fun e => edge.lt.ne (congrArg Span.pt e)), ?_⟩
  intro z xz zy
  exact edge.2 (lt_of_le_of_ne xz.le.1 (fun e => xz.ne (pt_inj e)))
    (lt_of_le_of_ne zy.le.1 (fun e => zy.ne (pt_inj e)))

#print axioms span_cover_iff
variable {P : Type u} [PartialOrder P] [Finite P] [Finite C]

/-- A colouring by families of maximal chains. Multiple colours on the
same chain are allowed. Deleting a duplicate cannot create a cycle. -/
def ForestCover (C : Type v) [PartialOrder C] (line : LinearIntervals C) (k : Nat) : Prop :=
  ∃ A : Fin k → Set (BarycentricSubdivision C),
    (∀ i, ∀ s ∈ A i, IsMax s) ∧
    (∀ i, (hasse (Span (A i) line)).IsAcyclic) ∧
    ∀ t : BarycentricSubdivision C, IsMax t → ∃ i, t ∈ A i

theorem chart_iff (line : LinearIntervals C) (base : C)
    (paths : ∀ y : C, (comparabilitySetoid C).r y base)
    {A : Set (BarycentricSubdivision C)} (sat : Saturated A) :
    IsCategoricalOpen (chart A) ↔ (hasse (Span A line)).IsAcyclic := by
  refine ⟨fun cat => forest line ?_, categorical base paths sat line⟩
  refine pull (OrderHom.id : C →o C) (fun c => ⟨c, fun _ _ => rfl⟩) cat ?_
  intro s hs
  rw [barycentricMap_id]
  exact ⟨s, hs, le_rfl⟩

omit [Finite C] in
/-- The chart of colour i consists of all faces of the maximal chains
whose images lie in the i-th open. -/
theorem forest_cover_of_source (line : LinearIntervals C) (m : C →o P)
    (extension : ∀ c : BinaryOneCocycle C, ∃ d : BinaryOneCocycle P,
      ∀ x y, d.weight (m x) (m y) = c.weight x y)
    {k : Nat} (before : HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision P)) k) :
    ForestCover C line k := by
  obtain ⟨U, cat, covers⟩ := before
  let A (i : Fin k) : Set (BarycentricSubdivision C) :=
    {s | IsMax s ∧ WithLowerSet.toLowerSet (barycentricMap m s) ∈ U i}
  refine ⟨A, fun _ _ h => h.1, fun i => forest line ?_, ?_⟩
  · exact pull m extension (cat i) (fun _ h => h.2)
  · intro t h
    obtain ⟨i, hi⟩ := covers (WithLowerSet.toLowerSet (barycentricMap m t))
    exact ⟨i, h, hi⟩

theorem cover_of_forests (line : LinearIntervals C) (base : C)
    (paths : ∀ y : C, (comparabilitySetoid C).r y base)
    {k : Nat} (fc : ForestCover C line k) :
    HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision C)) k := by
  obtain ⟨A, maximal, acyclic, covers⟩ := fc
  refine ⟨fun i => chart (A i),
    fun i => categorical base paths (saturated_max line (maximal i)) line (acyclic i), ?_⟩
  intro x
  obtain ⟨y, top⟩ := (Set.toFinite (Ici x.ofLowerSet)).exists_maximal ⟨x.ofLowerSet, show x.ofLowerSet ≤ x.ofLowerSet from le_rfl⟩
  have xy : x.ofLowerSet ≤ y := top.prop
  have ym : IsMax y := fun _ yz => top.le_of_ge (xy.trans yz) yz
  obtain ⟨i, hi⟩ := covers y ym
  exact ⟨i, y, hi, xy⟩

/-- A forest criterion for the first subdivision of a finite order,
with no bound on its height or cardinality. -/
theorem first_iff (line : LinearIntervals C) (base : C)
    (paths : ∀ y : C, (comparabilitySetoid C).r y base) (k : Nat) :
    HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision C)) k ↔
      ForestCover C line k :=
  ⟨forest_cover_of_source line (OrderHom.id : C →o C) (fun c => ⟨c, fun _ _ => rfl⟩),
   cover_of_forests line base paths⟩

/-- First subdivision cover bounds survive weak deletion followed by
a connected order retract with linearly ordered intervals. -/
theorem first_transfer {x : P} (diagram : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (line : LinearIntervals C) (base : C)
    (paths : ∀ y : C, (comparabilitySetoid C).r y base)
    {k : Nat} (before : HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision P)) k) :
    HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision C)) k :=
  cover_of_forests line base paths (forest_cover_of_source line diagram.toSource
    (WeakDeletionOrderRetract.liftOne diagram weak) before)

/-- Any loss requires incomparable points with both a common lower and a
common upper bound, in the very same surviving retract. -/
theorem interval_obstruction {x : P} (diagram : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (base : C)
    (paths : ∀ y : C, (comparabilitySetoid C).r y base)
    {k : Nat} (before : HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision P)) k)
    (lost : ¬ HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision C)) k) :
    ∃ a b r s : C, a < r ∧ r < b ∧ a < s ∧ s < b ∧ ¬ r ≤ s ∧ ¬ s ≤ r := by
  by_contra h
  apply lost
  refine first_transfer diagram weak ?_ base paths before
  intro a b r s ar rb as' sb
  by_contra denied
  obtain ⟨rs, sr⟩ := not_or.mp denied
  exact h ⟨a,b,r,s, lt_of_le_of_ne ar (fun e => rs (e.ge.trans as')),
    lt_of_le_of_ne rb (fun e => sr (sb.trans e.ge)),
    lt_of_le_of_ne as' (fun e => sr (e.ge.trans ar)),
    lt_of_le_of_ne sb (fun e => rs (rb.trans e.ge)), rs, sr⟩

#print axioms chart_iff
#print axioms forest_cover_of_source
#print axioms cover_of_forests
#print axioms first_iff
#print axioms first_transfer
#print axioms interval_obstruction
end FiniteTopology.ChainIntervals.First
