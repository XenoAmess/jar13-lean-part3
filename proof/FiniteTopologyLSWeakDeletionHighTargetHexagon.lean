module

public import FiniteTopologyLS
public import FiniteTopologyLSCupSquare
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSWeakDeletionHighTargetRetractBoundary
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u v

noncomputable def freeEdgeWeight {C : Type v} (p a s t : C) : ZMod 2 := by
  classical
  exact if s = p ∧ t = a then 1 else 0

theorem exists_free_edge_characteristic_cocycle
    {C : Type v} [PartialOrder C] {p a : C} (pm : IsMin p) (am : IsMax a)
    (pa : p < a) (free : ∀ z, ¬ (p < z ∧ z < a)) :
    ∃ c : BinaryOneCocycle C, ∀ s t, c.weight s t = freeEdgeWeight p a s t := by
  classical
  let w := freeEdgeWeight p a
  have diagonal (z : C) : w z z = 0 := by
    simp only [w, freeEdgeWeight, ite_eq_right_iff]
    rintro ⟨zp, za⟩
    exact (pa.ne (zp.symm.trans za)).elim
  refine ⟨⟨w, ?_⟩, fun _ _ => rfl⟩
  intro s t u st tu
  by_cases e₁ : s = t
  · subst t
    rw [diagonal, zero_add]
  by_cases e₂ : t = u
  · subst u
    rw [diagonal, add_zero]
  have st' := lt_of_le_of_ne st e₁
  have tu' := lt_of_le_of_ne tu e₂
  have aa : ¬(s = p ∧ t = a) := fun ⟨_, h⟩ => am.not_lt (h ▸ tu')
  have bb : ¬(t = p ∧ u = a) := fun ⟨h, _⟩ => pm.not_lt (h ▸ st')
  have cc : ¬(s = p ∧ u = a) := fun ⟨h, g⟩ => free t ⟨h ▸ st', g ▸ tu'⟩
  simp [w, freeEdgeWeight, aa, bb, cc]

/-- A binary cycle alternating between three minima and three maxima
can obstruct collecting all three maxima in one source chart. -/
theorem WeakDeletionOrderRetract.not_categoricalOpen_free_edge_hexagon
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] (diagram : WeakDeletionOrderRetract x C) (weak : IsWeakPoint x)
    {p q r a b c : C} (pq : p ≠ q) (pr : p ≠ r) (ab : a ≠ b)
    (pm : IsMin p) (am : IsMax a) (pa : p < a) (pb : p ≤ b)
    (qb : q ≤ b) (qc : q ≤ c) (rc : r ≤ c) (ra : r ≤ a)
    (free : ∀ z, ¬ (p < z ∧ z < a))
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (diagram.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (diagram.toSource b) ∈ U)
    (hc : WithLowerSet.toLowerSet (diagram.toSource c) ∈ U) :
    ¬ IsCategoricalOpen U := by
  classical
  intro categorical
  obtain ⟨co, formula⟩ := exists_free_edge_characteristic_cocycle pm am pa free
  obtain ⟨extended, agrees⟩ := WeakDeletionOrderRetract.liftOne diagram weak co
  obtain ⟨pot, exactOn⟩ := extended.exact_on_categoricalOpen categorical
  have lower := IsLowerSet.isOpen_iff_isLowerSet.mp categorical.1
  have hp := lower (diagram.toSource.monotone pa.le) ha
  have hq := lower (diagram.toSource.monotone qb) hb
  have hr := lower (diagram.toSource.monotone rc) hc
  have wpa := exactOn (diagram.toSource.monotone pa.le) hp ha
  have wpb := exactOn (diagram.toSource.monotone pb) hp hb
  have wqb := exactOn (diagram.toSource.monotone qb) hq hb
  have wqc := exactOn (diagram.toSource.monotone qc) hq hc
  have wrc := exactOn (diagram.toSource.monotone rc) hr hc
  have wra := exactOn (diagram.toSource.monotone ra) hr ha
  simp [agrees, formula, freeEdgeWeight, Ne.symm pq, Ne.symm pr, Ne.symm ab] at wpa wpb wqb wqc wrc wra
  have zero (v : ZMod 2) : v + v = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have contradiction : (1 : ZMod 2) = 0 := by
    linear_combination wpa + wpb + wqb + wqc + wrc + wra +
      zero (pot (diagram.toSource p)) + zero (pot (diagram.toSource q)) +
      zero (pot (diagram.toSource r)) + zero (pot (diagram.toSource a)) +
      zero (pot (diagram.toSource b)) + zero (pot (diagram.toSource c))
  exact one_ne_zero contradiction

/-- A categorical cover transfers once each of its charts can be replaced
by a categorical lower chart containing all of its target maxima. -/
theorem WeakDeletionOrderRetract.hasCategoricalOpenCover_of_maxima_transfer
    {P : Type u} [PartialOrder P] {x : P}
    {C : Type v} [PartialOrder C] [Finite C] (diagram : WeakDeletionOrderRetract x C)
    (charts : ∀ (U : Set (WithLowerSet P)), IsCategoricalOpen U →
      ∃ V : Set (WithLowerSet C), IsCategoricalOpen V ∧
        ∀ y : C, IsMax y → WithLowerSet.toLowerSet (diagram.toSource y) ∈ U →
          WithLowerSet.toLowerSet y ∈ V)
    {a : Nat} (cover : HasCategoricalOpenCover (WithLowerSet P) a) :
    HasCategoricalOpenCover (WithLowerSet C) a := by
  classical
  obtain ⟨U, cat, covers⟩ := cover
  choose V catV transfer using fun i => charts (U i) (cat i)
  refine ⟨V, catV, fun x => ?_⟩
  obtain ⟨y, maximal⟩ := (Set.toFinite (Ici x.ofLowerSet)).exists_maximal ⟨x.ofLowerSet, le_rfl⟩
  have xy : x.ofLowerSet ≤ y := maximal.prop
  have ym : IsMax y := fun _ yz => maximal.le_of_ge (xy.trans yz) yz
  obtain ⟨i, hi⟩ := covers (WithLowerSet.toLowerSet (diagram.toSource y))
  exact ⟨i, (IsLowerSet.isOpen_iff_isLowerSet.mp (catV i).1) xy (transfer i y ym hi)⟩

end FiniteTopology
