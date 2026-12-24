module

public import FiniteTopology
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSMaximalPairCover
public import FiniteTopologyLSWeakDeletionHighTargetBoundaryShape
public import FiniteTopologyLSWeakDeletionHighTargetGreatestCommon
public import FiniteTopologyLSWeakDeletionHighTargetPairChartMerge
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyObstructionStructure
public import FiniteTopologyOrderComponents
public import FiniteTopologyStructure
public import FiniteTopologyWeakDeletionComponentEquivalence
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u v

/-- For a unique middle point and ordinary category equal to the number
of maxima, every maximal pair remains separated in the source. -/
theorem two_maxima_separated_of_weakDeletion_retract_one_middle_tight
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C]
    (diagram : WeakDeletionOrderRetract x C) (weak : IsWeakPoint x)
    (paths : ∀ a b : C, (comparabilitySetoid C).r a b)
    (core : NoBeat C)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) (maxima C).card)
    (m : C) (mm : IsMiddle m) (only : ∀ y, IsMiddle y → y = m)
    {a b : C} (am : IsMax a) (bm : IsMax b) (ne : a ≠ b)
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (diagram.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (diagram.toSource b) ∈ U) :
    ¬ IsCategoricalOpen U := by
  classical
  have positive : 0 < (maxima C).card := Finset.card_pos.mpr ⟨a, mem_maxima.mpr am⟩
  have amB : ¬ a ≤ b := fun ab => ne (le_antisymm ab (am ab))
  have bmA : ¬ b ≤ a := fun ba => ne (le_antisymm (bm ba) ba)
  have lowerStr (y : C) (ya : y ≤ a) (yb : y ≤ b) : y < a ∧ y < b :=
    ⟨lt_of_le_of_ne ya (fun h => amB (h ▸ yb)), lt_of_le_of_ne yb (fun h => bmA (h ▸ ya))⟩
  have free (p q : C) (gap : ¬ (p < m ∧ m < q)) (z : C) :
      ¬ (p < z ∧ z < q) := fun ⟨pz, zq⟩ =>
    have zm : IsMiddle z := ⟨fun min => min.not_lt pz, fun max => max.not_lt zq⟩
    gap ⟨(only z zm) ▸ pz, (only z zm) ▸ zq⟩
  by_cases shared : m < a ∧ m < b
  · obtain ⟨r, rmin, ra, rb, gap⟩ : ∃ r : C, IsMin r ∧ r < a ∧ r < b ∧ ¬ r ≤ m := by
      apply Classical.byContradiction
      intro none
      have maxCommon (z : C) (za : z ≤ a) (zb : z ≤ b) : z ≤ m := by
        obtain ⟨za', zb'⟩ := lowerStr z za zb
        by_cases zm : IsMin z
        · exact Classical.byContradiction fun gap => none ⟨z, zm, za', zb', gap⟩
        · exact (only z ⟨zm, fun max => max.not_lt za'⟩).le
      have cover := hasCategoricalOpenCover_one_fewer_than_maxima_of_pair am bm ne
        (contractible_pair_union_of_greatest_common_lower shared.1.le shared.2.le maxCommon)
      exact ordinary.2 _ (by omega) cover
    obtain ⟨p, _, _, _, _, pM, _⟩ := exists_two_minima_below core mm.1
    have rp : r ≠ p := fun eq => gap (eq.symm ▸ pM.le)
    exact diagram.not_categoricalOpen_free_edge_rectangle weak rp ne rmin am
      ra rb.le (pM.trans shared.1).le (pM.trans shared.2).le (free r a (fun h => gap h.1.le)) ha hb
  · have minOfCommon (y : C) (ya : y ≤ a) (yb : y ≤ b) : IsMin y := by
      obtain ⟨ya', yb'⟩ := lowerStr y ya yb
      exact Classical.byContradiction fun notMin =>
        have eq := only y ⟨notMin, fun max => max.not_lt ya'⟩
        shared ⟨eq ▸ ya', eq ▸ yb'⟩
    obtain ⟨p, pa, pb⟩ : ∃ p : C, p ≤ a ∧ p ≤ b := by
      apply Classical.byContradiction
      intro none
      have categorical := isCategoricalOpen_pair_union_of_disjoint_lower (paths b a)
        (fun z za zb => none ⟨z, za, zb⟩)
      exact ordinary.2 _ (by omega)
        (hasCategoricalOpenCover_one_fewer_than_maxima_of_categorical_pair am bm ne categorical)
    obtain ⟨q, qa, qb, pq⟩ : ∃ q : C, q ≤ a ∧ q ≤ b ∧ p ≠ q := by
      apply Classical.byContradiction
      intro none
      have onlyCommon (z : C) (za : z ≤ a) (zb : z ≤ b) : z ≤ p := by
        have eq : p = z := Classical.byContradiction fun h => none ⟨z, za, zb, h⟩
        exact eq.symm.le
      exact ordinary.2 _ (by omega) (hasCategoricalOpenCover_one_fewer_than_maxima_of_pair am bm ne
        (contractible_pair_union_of_greatest_common_lower pa pb onlyCommon))
    have pm := minOfCommon p pa pb
    have pStrict := lowerStr p pa pb
    by_cases e : m < a
    · have eB : ¬ m < b := fun h => shared ⟨e, h⟩
      exact diagram.not_categoricalOpen_free_edge_rectangle weak pq ne.symm pm bm
        pStrict.2 pa qb qa (free p b (fun h => eB h.2)) hb ha
    · exact diagram.not_categoricalOpen_free_edge_rectangle weak pq ne pm am
        pStrict.1 pb qa qb (free p a (fun h => e h.2)) ha hb

/-- An ordinary rise at the b+6 source size has three minima and either
one or two middle points in the target. -/
theorem target_layer_shape_of_weakDeletion_rise_add_six_three_minima
    {P : Type u} [PartialOrder P] [Finite P] {x : P} (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1)
    [Fintype {y : P // y ≠ x}] {a b : Nat} (bLow : 2 ≤ b)
    (size : Nat.card P ≤ b + 6)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet {y : P // y ≠ x}) b) (rise : a < b) :
    let Q := {y : P // y ≠ x}
    NoBeat Q ∧ ((minima Q).card, (middle Q).card, (maxima Q).card) ∈
      ({(3, 1, b + 1), (3, 2, b)} : Finset (Nat × Nat × Nat)) := by
  classical
  let Q := {y : P // y ≠ x}
  obtain ⟨core, shape⟩ := target_layer_shape_of_weakDeletion_rise_add_six weak connected bLow size before after rise
  change ((minima Q).card, (middle Q).card, (maxima Q).card) ∈
      ({(3, 1, b + 1), (4, 1, b), (3, 2, b)} : Finset (Nat × Nat × Nat)) at shape
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at shape
  change NoBeat Q ∧ ((minima Q).card, (middle Q).card, (maxima Q).card) ∈
      ({(3, 1, b + 1), (3, 2, b)} : Finset (Nat × Nat × Nat))
  refine ⟨core, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rcases shape with first | other | last
  · exact Or.inl first
  · obtain ⟨_, one, tight⟩ := other
    have connectedQ : orderComponentCount Q = 1 :=
      (orderComponentCount_delete_weakPoint x weak).trans connected
    have paths (a b : Q) : (comparabilitySetoid Q).r a b :=
      (orderComponentCount_eq_one_iff_connected b).mp connectedQ a
    have pos : 0 < (middle Q).card := by omega
    obtain ⟨m, mm⟩ := Finset.card_pos.mp pos
    have only (y : Q) (ym : IsMiddle y) : y = m :=
      Finset.card_le_one.mp (by omega) y (mem_middle.mpr ym) m mm
    let diagram : WeakDeletionOrderRetract x Q := WeakDeletionOrderRetract.identity x
    have bound := maxima_card_le_of_separating_weakDeletion_charts diagram
      (two_maxima_separated_of_weakDeletion_retract_one_middle_tight diagram weak paths core
        (tight.symm ▸ after) m (mem_middle.mp mm) only) before.1
    omega
  · exact Or.inr last

end FiniteTopology
