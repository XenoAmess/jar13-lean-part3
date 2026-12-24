module

public import FiniteTopology
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSWeakDeletionHighTargetBoundaryShape
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyLSWeakDeletionHighTargetThreeMiddleEdge
public import FiniteTopologyLSWeakDeletionHighTargetThreeMiddleHeight
public import FiniteTopologyLSWeakDeletionHighTargetThreeMiddleLambda
public import FiniteTopologyLSWeakDeletionHighTargetThreeMiddleV
public import FiniteTopologyLSWeakDeletionHighTargetThreeMinimaTwoMiddle
public import FiniteTopologyObstructionStructure
public import FiniteTopologyStructure
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u v

/-- The comparable middle cases leave no source chart that collects two
distinct maximal points of a tight target retract. -/
theorem two_maxima_separated_of_weakDeletion_three_middle_comparable
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C] (d : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (core : NoBeat C)
    (noIsolated : ∀ z : C, ¬ (IsMin z ∧ IsMax z))
    (fewMinima : (minima C).card ≤ 3) (fewMiddle : (middle C).card ≤ 3)
    {i j : C} (im : IsMiddle i) (jm : IsMiddle j) (ij : i < j)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) (maxima C).card)
    {a b : C} (am : IsMax a) (bm : IsMax b) (ab : a ≠ b)
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (d.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (d.toSource b) ∈ U) : ¬ IsCategoricalOpen U := by
  classical
  by_cases third : ∃ k, IsMiddle k ∧ k ≠ i ∧ k ≠ j
  · obtain ⟨k, km, ki, kj⟩ := third
    have allMiddle {z : C} (zm : IsMiddle z) : z = i ∨ z = j ∨ z = k := by
      have sub : ({i,j,k} : Finset C) ⊆ middle C := by
        intro x inside
        simp only [Finset.mem_insert, Finset.mem_singleton] at inside
        rcases inside with rfl | rfl | rfl
        · exact mem_middle.mpr im
        · exact mem_middle.mpr jm
        · exact mem_middle.mpr km
      have three : ({i,j,k} : Finset C).card = 3 := by simp [ij.ne, ki.symm, kj.symm]
      have eq := Finset.eq_of_subset_of_card_le sub (by omega)
      have inside := mem_middle.mpr zm
      rw [← eq] at inside
      simpa only [Finset.mem_insert, Finset.mem_singleton] using inside
    have noJK : ¬ j < k := fun jk =>
      no_middle_chain_of_at_most_three_minima_and_middle core fewMinima fewMiddle im jm km ij jk
    have noKI : ¬ k < i := fun ki =>
      no_middle_chain_of_at_most_three_minima_and_middle core fewMinima fewMiddle km im jm ki ij
    by_cases ik : i < k
    · have noKJ : ¬ k < j := fun kj' =>
        no_middle_chain_of_at_most_three_minima_and_middle core fewMinima fewMiddle im km jm ik kj'
      exact two_maxima_separated_of_weakDeletion_three_middle_lambda
        d weak core noIsolated fewMinima im ij ik kj.symm noJK noKJ
        (fun {_} m => allMiddle m) ordinary am bm ab ha hb
    by_cases kj' : k < j
    · have swizzle {z : C} (zm : IsMiddle z) : z = i ∨ z = k ∨ z = j := by
        rcases allMiddle zm with eq | eq | eq
        · exact Or.inl eq
        · exact Or.inr (Or.inr eq)
        · exact Or.inr (Or.inl eq)
      exact two_maxima_separated_of_weakDeletion_three_middle_v
        d weak core noIsolated fewMinima im km jm ij kj' ki.symm ik noKI
        (fun {_} h => swizzle h) ordinary am bm ab ha hb
    have oneEdge {p q : C} (pm : IsMiddle p) (qm : IsMiddle q) (pq : p < q) : p = i ∧ q = j := by
      rcases allMiddle pm with ep | ep | ep
      · rcases allMiddle qm with eq | eq | eq
        · subst p
          subst q
          exact (lt_irrefl _ pq).elim
        · exact ⟨ep,eq⟩
        · exact (ik (ep ▸ eq ▸ pq)).elim
      · rcases allMiddle qm with eq | eq | eq
        · exact (asymm ij (ep ▸ eq ▸ pq)).elim
        · subst p
          subst q
          exact (lt_irrefl _ pq).elim
        · exact (noJK (ep ▸ eq ▸ pq)).elim
      · rcases allMiddle qm with eq | eq | eq
        · exact (noKI (ep ▸ eq ▸ pq)).elim
        · exact (kj' (ep ▸ eq ▸ pq)).elim
        · subst p
          subst q
          exact (lt_irrefl _ pq).elim
    exact two_maxima_separated_of_weakDeletion_three_middle_edge
      d weak core noIsolated fewMinima im jm km ij ki.symm kj.symm
      (fun {_} h => allMiddle h) (fun {_ _} h h' pq => oneEdge h h' pq) ordinary am bm ab ha hb
  · have small : (middle C).card ≤ 2 := by
      have sub : middle C ⊆ ({i,j} : Finset C) := by
        intro z hint
        have zm := mem_middle.mp hint
        by_cases eq : z = i
        · simp [eq]
        by_cases e : z = j
        · simp [e]
        exact (third ⟨z,zm,eq,e⟩).elim
      exact (Finset.card_le_card sub).trans (by simp [ij.ne])
    exact two_maxima_separated_of_weakDeletion_retract_three_minima_two_middle
      d weak core fewMinima small noIsolated ordinary im jm ij.ne am bm ab ha hb

theorem maxima_card_le_sourceOrdinary_of_weakDeletion_three_middle_comparable_tight
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C] (d : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (core : NoBeat C)
    (noIsolated : ∀ z : C, ¬ (IsMin z ∧ IsMax z))
    (fewMinima : (minima C).card ≤ 3) (fewMiddle : (middle C).card ≤ 3)
    {i j : C} (im : IsMiddle i) (jm : IsMiddle j) (ij : i < j)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) (maxima C).card)
    {a : Nat} (cover : HasCategoricalOpenCover (WithLowerSet P) a) :
    (maxima C).card ≤ a :=
  maxima_card_le_of_separating_weakDeletion_charts d
    (two_maxima_separated_of_weakDeletion_three_middle_comparable d weak core
      noIsolated fewMinima fewMiddle im jm ij ordinary) cover

end FiniteTopology
