module

public import Batteries.Tactic.OpenPrivate
public import FiniteTopologyHasseStarCycle
public import FiniteTopologyLSWeakDeletionHighTargetOneMiddleForest
public import FiniteTopologyLSPrimeCoverColouring
public import FiniteTopologyLSWeakDeletionHighTargetHexagon
import all FiniteTopologyLSWeakDeletionHighTargetOneMiddleForest

@[expose] public section

/-! Finite orders with one intermediate point have a graph-theoretic
criterion for categorical charts and minimum ordinary covers. -/

namespace FiniteTopology

open Set Topology SimpleGraph ObstructionStructure
open private isBridge_of_potential from FiniteTopologyLSWeakDeletionHighTargetOneMiddleForest

/-- An exposed covering edge in a categorical chart is a bridge. -/
private theorem exposed_chart_edge_isBridge
    {P : Type*} [PartialOrder P] [Finite P] {S : Set P}
    (lower : IsLowerSet S) {x y : S} (edge : x ⋖ y)
    (minimal : IsMin x.val) (maximal : IsMax y.val)
    (categorical : IsCategoricalOpen (WithLowerSet.ofLowerSet ⁻¹' S)) :
    (hasse S).IsBridge s(x,y) := by
  classical
  have cov : x.val ⋖ y.val :=
    ⟨edge.lt,fun z xz zy => @edge.2 ⟨z,lower zy.le y.property⟩ xz zy⟩
  obtain ⟨c,formula⟩ := exists_free_edge_characteristic_cocycle minimal maximal cov.lt
    (fun _ h => cov.2 h.1 h.2)
  obtain ⟨potential,exactOn⟩ := c.exact_on_categoricalOpen categorical
  let p (z : S) := potential z.val
  have weight {a b : S} (ab : a ≤ b) :
      freeEdgeWeight x.val y.val a.val b.val = p a + p b := by
    simpa only [formula] using exactOn ab a.property b.property
  have selfZero (z : ZMod 2) : z + z = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have different : p x ≠ p y := by
    intro eq
    have one := weight edge.lt.le
    rw [eq,selfZero] at one
    simp [freeEdgeWeight] at one
  refine isBridge_of_potential (G := hasse S) (Or.inl edge) p different ?_
  have equal {a b : S} (ab : a ≤ b) (avoid : s(x,y) ≠ s(a,b)) : p a = p b := by
    have away : ¬ (a.val = x.val ∧ b.val = y.val) := by
      rintro ⟨ax,by'⟩
      exact avoid (by rw [show a = x from Subtype.ext ax,show b = y from Subtype.ext by'])
    have zero := weight ab
    simp only [freeEdgeWeight,if_neg away] at zero
    have h := congrArg (fun z : ZMod 2 => z + p b) zero
    simpa only [zero_add,add_assoc,selfZero,add_zero] using h.symm
  intro a b adj avoid
  rcases adj with ab | ba
  · exact equal ab.lt.le avoid
  · exact (equal ba.lt.le (by simpa only [Sym2.eq_swap] using avoid)).symm

/-- In a finite order with at most one intermediate point, the Hasse graph
of any categorical lower chart is a forest. -/
theorem hasseForest_of_categoricalOpen_of_unique_middle
    {P : Type*} [PartialOrder P] [Finite P] (m : P)
    (only : ∀ y, IsMiddle y → y = m)
    (S : Set P) (lower : IsLowerSet S)
    (categorical : IsCategoricalOpen (WithLowerSet.ofLowerSet ⁻¹' S)) :
    (hasse S).IsAcyclic := by
  refine SimpleGraph.isAcyclic_of_bridges_away_from_ambient_vertex (S := S) (H := hasse S) m ?_
  have forward {a b : S} (ab : a ⋖ b) (am : a.val ≠ m) (bm : b.val ≠ m) :
      (hasse S).IsBridge s(a,b) := by
    have minA : IsMin a.val := by
      by_contra h
      exact am (only a.val ⟨h,fun mx => mx.not_lt ab.lt⟩)
    have maxB : IsMax b.val := by
      by_contra h
      exact bm (only b.val ⟨fun mn => mn.not_lt ab.lt,h⟩)
    exact exposed_chart_edge_isBridge lower ab minA maxB categorical
  intro a b adj am bm
  rcases adj with ab | ba
  · exact forward ab am bm
  · rw [Sym2.eq_swap]
    exact forward ba bm am

/-- Categorical lower charts in a connected finite order with at most one
intermediate point are precisely the lower charts with acyclic Hasse graph. -/
theorem categoricalOpen_iff_hasseForest_of_unique_middle
    {P : Type*} [PartialOrder P] [Finite P] (base : P)
    (connected : ∀ p, (comparabilitySetoid P).r p base)
    (m : P) (only : ∀ y, IsMiddle y → y = m)
    (S : Set P) (lower : IsLowerSet S) :
    IsCategoricalOpen (WithLowerSet.ofLowerSet ⁻¹' S) ↔ (hasse S).IsAcyclic :=
  ⟨hasseForest_of_categoricalOpen_of_unique_middle m only S lower,
    hasseForest_isCategoricalOpen base connected S lower⟩

/-- Computing ordinary covers on this class reduces to assigning maxima
to colours and testing the corresponding Hasse graphs for cycles. -/
theorem hasCategoricalOpenCover_iff_primeHasseForests_of_unique_middle
    {P : Type*} [PartialOrder P] [Fintype P] (base : P)
    (connected : ∀ p, (comparabilitySetoid P).r p base)
    (m : P) (only : ∀ y, IsMiddle y → y = m) (k : Nat) :
    HasCategoricalOpenCover (WithLowerSet P) k ↔
      ∃ colour : (maxima P) → Fin k, ∀ i : Fin k,
        (hasse {x : P | ∃ a : (maxima P), colour a = i ∧ x ≤ a.val}).IsAcyclic := by
  have chart (colour : (maxima P) → Fin k) (i : Fin k) :=
    categoricalOpen_iff_hasseForest_of_unique_middle base connected m only
      {x : P | ∃ a : (maxima P), colour a = i ∧ x ≤ a.val}
      (fun _ _ xy ⟨a,ha,hy⟩ => ⟨a,ha,xy.trans hy⟩)
  rw [hasCategoricalOpenCover_iff_primeColouring]
  constructor
  · rintro ⟨colour,h⟩
    exact ⟨colour,fun i => (chart colour i).mp (h i)⟩
  · rintro ⟨colour,h⟩
    exact ⟨colour,fun i => (chart colour i).mpr (h i)⟩

#print axioms hasseForest_of_categoricalOpen_of_unique_middle
#print axioms categoricalOpen_iff_hasseForest_of_unique_middle
#print axioms hasCategoricalOpenCover_iff_primeHasseForests_of_unique_middle

end FiniteTopology