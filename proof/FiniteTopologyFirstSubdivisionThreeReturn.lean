module

public import FiniteTopologyFirstSubdivisionThreeBridge
public import FiniteTopologyFirstSubdivisionDiamondLevels
public import FiniteTopologyFirstSubdivisionReturnMotion

@[expose] public section

namespace FiniteTopology.ChainIntervals.First
open Set Topology ContinuousMap
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {C : Type v} [PartialOrder C] {P : Type u} [PartialOrder P]

/-- The set of vertices we must fix is determined by exceptional covers.
There is no need to control the other vertices in the final slide. -/
theorem rich_supported {A : Set (BarycentricSubdivision C)} (pot : Potentials A)
    {T : Finset C} (rich : NoLeaf (StepEdge A) T)
    (W : Finset C) (size : W.card ≤ 3)
    (mid : ∀ l p u : C, l < p → p < u → p ∈ W)
    {allowed : C → Prop}
    (hit : ∀ p a : C, p ⋖ a → ¬ Crosses p a → allowed p ∧ allowed a) :
    ∀ x ∈ T, allowed x := by
  intro x hx
  obtain ⟨y,hy,xy,_⟩ := rich x hx x
  have no := no_cut_three reverse_step step_ne rich W size (outside_separator pot mid) hx hy
  rcases xy.2 with up | down
  · exact (hit x y up (fun h => no (unique_bridge pot up xy.1 h))).1
  · exact (hit y x down (fun h => no (separates_symm reverse_step
      (unique_bridge pot down (reverse_step xy).1 h)))).2

theorem categorical_three [Finite C] (paths : ∀ a b : C, (comparabilitySetoid C).r a b)
    (W : Finset C) (size : W.card ≤ 3)
    (mid : ∀ l p u : C, l < p → p < u → p ∈ W)
    {allowed : C → Prop}
    (hit : ∀ p a : C, p ⋖ a → ¬ Crosses p a → allowed p ∧ allowed a)
    (m : C →o P) {U : Set (WithLowerSet (BarycentricSubdivision P))} (cat : IsCategoricalOpen U)
    {A : Set (BarycentricSubdivision C)} (maximal : ∀ t ∈ A, IsMax t) (pot : Potentials A)
    (maps : ∀ t ∈ A, WithLowerSet.toLowerSet (barycentricMap m t) ∈ U)
    (f : P → C) (ok : ∀ i j, i ≤ j → Compares (f i) (f j))
    (j : C → C)
    (single : ∀ a b, allowed a → allowed b → Compares a b → Compares (j a) (j b))
    (left : ∀ a b, allowed a → allowed b → Compares a b → Compares a (j b))
    (right : ∀ a b, allowed a → allowed b → Compares a b → Compares (j a) (f (m b))) :
    IsCategoricalOpen (chart A) := by
  classical
  let D := BarycentricSubdivision C
  let : PartialOrder (WithLowerSet D) := inferInstanceAs (PartialOrder D)
  let : Finite (WithLowerSet D) := inferInstanceAs (Finite D)
  let V := chart A
  let g : V →o D := ⟨fun i => i.val.ofLowerSet, fun _ _ h => h⟩
  let : Fintype C := Fintype.ofFinite _
  have start : Within A (· ∈ (Finset.univ : Finset C)) g :=
    fun i => ⟨i.property,fun _ _ => Finset.mem_univ _⟩
  have intact : Unbroken A (Finset.univ : Finset C) := by
    intro t ht x y z _ _ _ _ _ _ _
    exact Finset.mem_univ _
  have null : NullFaces g := by
    refine prune_to_rich maximal paths ?_ intact start
    intro R rich h within
    refine null_via_slides m cat maps f ok (g := h) (allowed := allowed) ?_ j single left right
    exact fun i => ⟨(within i).1,fun a ha =>
      rich_supported pot rich W size mid hit a ((within i).2 a ha)⟩
  obtain ⟨z,h⟩ := null
  refine ⟨IsLowerSet.isOpen_iff_isLowerSet.mpr ?_,WithLowerSet.toLowerSet z,?_⟩
  · rintro i j le ⟨t,ht,incl⟩
    exact ⟨t,ht,le.trans incl⟩
  · exact (Homotopic.refl (liftLowerSubspace V)).hcomp (lowerSet_homotopic_iff_eqvGen_le.mpr h)


#print axioms rich_supported
#print axioms categorical_three
end FiniteTopology.ChainIntervals.First
