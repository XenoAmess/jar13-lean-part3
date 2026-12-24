module

public import FiniteTopologyFacePoset
public import FiniteTopologyHomotopyFence
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSSubdivisionCover
public import FiniteTopologyLSWeakDeletionHighTargetBoundaryShape
public import FiniteTopologyObstructionStructure
public import FiniteTopologyOrderComponents
public import FiniteTopologySharpRiseElementary
public import FiniteTopologySmallLSForestCharts

@[expose] public section

namespace FiniteTopology

open Set Topology ContinuousMap ObstructionStructure

universe u

/-- Two disjoint maximal principal charts form one categorical open in a
connected ambient order. -/
theorem isCategoricalOpen_pair_union_of_disjoint_lower
    {P : Type u} [PartialOrder P] [Finite P] {a b : P}
    (paths : (comparabilitySetoid P).r b a)
    (disjoint : ∀ z : P, z ≤ a → ¬ z ≤ b) :
    IsCategoricalOpen {z : WithLowerSet P | z.ofLowerSet ≤ a ∨ z.ofLowerSet ≤ b} := by
  classical
  let U : Set (WithLowerSet P) := {z | z.ofLowerSet ≤ a ∨ z.ofLowerSet ≤ b}
  letI : PartialOrder (WithLowerSet P) := inferInstanceAs (PartialOrder P)
  letI : Finite (WithLowerSet P) := Finite.of_equiv P WithLowerSet.toLowerSet
  let f : U →o P := ⟨fun y => y.val.ofLowerSet, fun _ _ h => h⟩
  have same {u v : U} (uv : u ≤ v) : (u.val.ofLowerSet ≤ a ↔ v.val.ofLowerSet ≤ a) := by
    have le : u.val.ofLowerSet ≤ v.val.ofLowerSet := uv
    constructor
    · intro ua
      exact v.property.resolve_right (fun vb => disjoint u.val.ofLowerSet ua (le.trans vb))
    · exact le.trans
  let move (p : P) : U →o P :=
    ⟨fun y => if y.val.ofLowerSet ≤ a then a else p, by
      intro u v uv
      simp [same uv]⟩
  have step : f ≤ move b := fun z => by
    change z.val.ofLowerSet ≤ (if z.val.ofLowerSet ≤ a then a else b)
    by_cases za : z.val.ofLowerSet ≤ a
    · simpa only [if_pos za] using za
    · simpa only [if_neg za] using z.property.resolve_left za
  have moveAlong {p q : P} (le : p ≤ q) : move p ≤ move q := fun z => by
    change (if z.val.ofLowerSet ≤ a then a else p) ≤
      (if z.val.ofLowerSet ≤ a then a else q)
    by_cases za : z.val.ofLowerSet ≤ a <;> simp [za, le]
  have pathThrough {s t : P} (p : Relation.ReflTransGen (fun p q : P => p ≤ q ∨ q ≤ p) s t) :
      Relation.EqvGen (· ≤ ·) (move s) (move t) := by
    induction p with
    | refl => exact .refl _
    | @tail u v _ edge ih =>
      exact .trans _ _ _ ih (edge.elim (fun h => .rel _ _ (moveAlong h))
        (fun h => .symm _ _ (.rel _ _ (moveAlong h))))
  have path := pathThrough paths
  have last : move a = OrderHom.const U a := by
    apply DFunLike.ext
    intro z
    simp [move]
  rw [last] at path
  have hom := (lowerSet_homotopic_of_pointwise_le f (move b) step).trans
    (lowerSet_homotopic_iff_eqvGen_le.mpr path)
  refine ⟨IsLowerSet.isOpen_iff_isLowerSet.mpr (fun _ _ h mem => mem.imp h.trans h.trans),
    WithLowerSet.toLowerSet a, ?_⟩
  exact (Homotopic.refl (liftLowerSubspace U)).hcomp hom

/-- When the union of two distinct maximal principal charts is categorical,
one chart replaces both in the maximum-indexed cover. -/
theorem hasCategoricalOpenCover_one_fewer_than_maxima_of_categorical_pair
    {P : Type u} [PartialOrder P] [Fintype P]
    {a b : P} (ha : IsMax a) (hb : IsMax b) (ne : a ≠ b)
    (categorical : IsCategoricalOpen {x : WithLowerSet P | x.ofLowerSet ≤ a ∨ x.ofLowerSet ≤ b}) :
    HasCategoricalOpenCover (WithLowerSet P) ((maxima P).card - 1) := by
  classical
  let W : Set (WithLowerSet P) := {x | x.ofLowerSet ≤ a ∨ x.ofLowerSet ≤ b}
  let s := (maxima P).erase b
  have count : s.card = (maxima P).card - 1 := Finset.card_erase_of_mem (mem_maxima.mpr hb)
  let e : s ≃ Fin ((maxima P).card - 1) :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans count)
  let U (i : Fin ((maxima P).card - 1)) : Set (WithLowerSet P) :=
    if (e.symm i).val = a then W else Iic (WithLowerSet.toLowerSet (e.symm i).val)
  refine ⟨U, ?_, ?_⟩
  · intro i
    by_cases h : (e.symm i).val = a
    · simpa only [U, if_pos h] using categorical
    · simpa only [U, if_neg h] using
        DiscreteMaxima.principal_lower_categorical (WithLowerSet.toLowerSet (e.symm i).val)
  · intro x
    obtain ⟨q, hq⟩ := (Set.toFinite (Ici x.ofLowerSet)).exists_maximal ⟨x.ofLowerSet, le_rfl⟩
    have hx : x.ofLowerSet ≤ q := hq.prop
    have maximal : IsMax q := fun _ h => hq.le_of_ge (hx.trans h) h
    by_cases eq : q = b
    · let i := e ⟨a, Finset.mem_erase.mpr ⟨ne, mem_maxima.mpr ha⟩⟩
      have hi : (e.symm i).val = a := by simp [i]
      exact ⟨i, by simpa only [U, if_pos hi] using (show x ∈ W from Or.inr (eq ▸ hx))⟩
    · let i := e ⟨q, Finset.mem_erase.mpr ⟨eq, mem_maxima.mpr maximal⟩⟩
      have hi : (e.symm i).val = q := by simp [i]
      refine ⟨i, ?_⟩
      by_cases qa : q = a
      · simpa only [U, hi, if_pos qa] using (show x ∈ W from Or.inl (qa ▸ hx))
      · simpa only [U, hi, if_neg qa] using
          (show x ∈ Iic (WithLowerSet.toLowerSet q) from hx)

end FiniteTopology
