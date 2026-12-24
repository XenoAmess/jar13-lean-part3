module

public import FiniteTopologyRiseTightCentral

@[expose] public section

namespace FiniteTopology.RiseTight
open Set Topology ContinuousMap ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {P : Type u} [PartialOrder P] [Finite P] {x : P}
variable {C : Type v} [PartialOrder C]

/-- A chart forces intersection of the two supporting ideals on one side. -/
theorem tip_meet (d : WeakDeletionOrderRetract x C) (weak : IsWeakPoint x)
    {a b m i r : C} (am : IsMax a) (ab : a ≠ b)
    (ma : m < a) (mb : m < b) (ra : r ≤ a) (rb : r ≤ b) (miss : ¬ r ≤ m)
    (side : ∀ {z : C}, IsMiddle z → z < a → z = m ∨ z = i)
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (d.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (d.toSource b) ∈ U) (cat : IsCategoricalOpen U) :
    ∃ p : C, p ≤ m ∧ p ≤ i := by
  by_contra separated
  have cut {z t : C} (zt : z < t) (ta : t < a) : z ≤ m ↔ t ≤ m := by
    refine ⟨fun zm => ?_,fun tm => zt.le.trans tm⟩
    rcases side ⟨fun h => h.not_lt zt, fun h => h.not_lt ta⟩ ta with eq|eq
    · exact eq.le
    exact (separated ⟨z,zm,zt.le.trans eq.le⟩).elim
  exact d.not_categoricalOpen_rectangle_of_tip_cut weak am ab ma.le mb.le ra rb
    (· ≤ m) ma.not_ge cut le_rfl miss ha hb cat

theorem strict_pair {a b z : C} (am : IsMax a) (bm : IsMax b) (ab : a ≠ b)
    (za : z ≤ a) (zb : z ≤ b) : z < a ∧ z < b :=
  ⟨lt_of_le_of_ne za (fun eq => ab (le_antisymm (eq ▸ zb) (am (eq ▸ zb)))),
    lt_of_le_of_ne zb (fun eq => ab (le_antisymm (bm (eq ▸ za)) (eq ▸ za)))⟩

/-- A common point outside the unique shared ideal has an intermediate on each side. -/
theorem outside_pair (d : WeakDeletionOrderRetract x C) (weak : IsWeakPoint x)
    {a b m : C} (am : IsMax a) (bm : IsMax b) (ab : a ≠ b)
    (ma : m < a) (mb : m < b)
    (only : ∀ {z : C}, IsMiddle z → z < a → z < b → z = m)
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (d.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (d.toSource b) ∈ U) (cat : IsCategoricalOpen U)
    {r : C} (ra : r ≤ a) (rb : r ≤ b) (miss : ¬ r ≤ m) :
    IsMin r ∧ (∃ i : C, r < i ∧ i < a) ∧ (∃ j : C, r < j ∧ j < b) := by
  obtain ⟨ra',rb'⟩ := strict_pair am bm ab ra rb
  have rm : IsMin r := by
    by_contra mn
    exact miss (only ⟨mn,fun h => h.not_lt ra'⟩ ra' rb').le
  have ne : r ≠ m := fun g => miss g.le
  refine ⟨rm,?_,?_⟩
  · by_contra missing
    exact d.not_categoricalOpen_free_edge_rectangle weak ne ab rm am ra' rb ma.le mb.le
      (fun z hz => missing ⟨z,hz⟩) ha hb cat
  by_contra missing
  exact d.not_categoricalOpen_free_edge_rectangle weak ne ab.symm rm bm rb' ra mb.le ma.le
    (fun z hz => missing ⟨z,hz⟩) hb ha cat

theorem common_tip (d : WeakDeletionOrderRetract x C) (weak : IsWeakPoint x)
    {a b m i j r : C}
    (mids : ∀ {z : C}, IsMiddle z → z = m ∨ z = i ∨ z = j)
    (ma : m < a) (mb : m < b) (ia : i < a) (jb : j < b) (notIB : ¬ i ≤ b)
    (rm : IsMin r) (ri : r < i) (rj : r < j) (miss : ¬ r ≤ m)
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (d.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (d.toSource b) ∈ U) (cat : IsCategoricalOpen U) :
    ∃ t : C, i ≤ t ∧ j ≤ t := by
  by_contra separated
  have keep {y z : C} (ry : r < y) (yz : y < z) : i ≤ y ↔ i ≤ z := by
    refine ⟨fun iy => iy.trans yz.le, fun iz => ?_⟩
    have ym : IsMiddle y := ⟨fun h => h.not_lt ry,fun h => h.not_lt yz⟩
    rcases mids ym with eq|eq|eq
    · exact (miss (ry.le.trans eq.le)).elim
    · exact eq.ge
    exact (separated ⟨z,iz,eq.ge.trans yz.le⟩).elim
  exact d.not_categoricalOpen_minimum_upper_partition weak (fun g => miss g.le)
    rm (ri.trans ia) (rj.trans jb) ma.le mb.le (i ≤ ·) ia.le notIB keep ha hb cat

#print axioms tip_meet
#print axioms strict_pair
#print axioms outside_pair
#print axioms common_tip
end FiniteTopology.RiseTight
