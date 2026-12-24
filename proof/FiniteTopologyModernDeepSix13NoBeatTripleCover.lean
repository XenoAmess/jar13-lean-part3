module

public import FiniteTopologyR139MinimalTwoMiddleCategoryFloorShared
import all FiniteTopologyR139TwoMiddleCompatibleAnchors
import all FiniteTopologyLSDiscreteMaxima
import Mathlib.Order.Preorder.Finite
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.R139TwoMiddle

open Topology Set ObstructionStructure ContinuousMap
open private R139TwoMiddle.liftToLowerSubspace from FiniteTopologyR139TwoMiddleCompatibleAnchors
open private DiscreteMaxima.principal_lower_categorical from FiniteTopologyLSDiscreteMaxima

abbrev tripleOpen {P : Type*} [PartialOrder P] (a b c : P) : Set (WithLowerSet P) :=
  {z | z.ofLowerSet ≤ a ∨ z.ofLowerSet ≤ b ∨ z.ofLowerSet ≤ c}

/-- The parts of two lower cones that meet a third cone can be moved to
separate anchors inside that third cone. Any point shared by the first
two cones already lies inside the third. -/
theorem categorical_triple_of_shared_overlap {P : Type*} [PartialOrder P]
    {a b c l r : P} (la : l ≤ a) (rb : r ≤ b) (lc : l ≤ c) (rc : r ≤ c)
    (left : ∀ z : P, z ≤ a → z ≤ c → z ≤ l)
    (right : ∀ z : P, z ≤ b → z ≤ c → z ≤ r)
    (cross : ∀ z : P, z ≤ a → z ≤ b → z ≤ c) :
    IsCategoricalOpen (tripleOpen a b c) := by
  classical
  letI : PartialOrder (WithLowerSet P) := inferInstanceAs (PartialOrder P)
  let U := tripleOpen a b c
  let val (z : U) : P := z.val.ofLowerSet
  let source : U →o P := ⟨val, fun _ _ h => h⟩
  have sides (z : U) (outside : ¬ val z ≤ c) : val z ≤ a ∨ val z ≤ b := by
    rcases z.property with first | second | third
    · exact Or.inl first
    · exact Or.inr second
    · exact (outside third).elim
  have same {u v : U} (uv : val u ≤ val v) (outside : ¬ val u ≤ c) :
      val u ≤ a ↔ val v ≤ a := by
    refine ⟨?_, uv.trans⟩
    intro ua
    by_contra! no
    have notVC : ¬ val v ≤ c := fun vc => outside (uv.trans vc)
    exact outside (cross (val u) ua (uv.trans ((sides v notVC).resolve_left no)))
  let fold (p q : P) (lp : l ≤ p) (rq : r ≤ q) : U →o P :=
    ⟨fun z => if val z ≤ c then val z else if val z ≤ a then p else q, by
      intro u v h
      have uv : val u ≤ val v := h
      by_cases vc : val v ≤ c
      · simpa only [if_pos vc, if_pos (uv.trans vc)] using uv
      · by_cases uc : val u ≤ c
        · by_cases va : val v ≤ a
          · simpa only [if_pos uc, if_neg vc, if_pos va] using
              (left (val u) (uv.trans va) uc).trans lp
          · have vb := (sides v vc).resolve_left va
            simpa only [if_pos uc, if_neg vc, if_neg va] using
              (right (val u) (uv.trans vb) uc).trans rq
        · simp only [if_neg vc, if_neg uc, same uv uc, le_refl]⟩
  have rise (z : U) : source z ≤ fold a b la rb z := by
    change val z ≤ (if val z ≤ c then val z else if val z ≤ a then a else b)
    by_cases zc : val z ≤ c
    · simp only [if_pos zc, le_refl]
    · by_cases za : val z ≤ a
      · simpa only [if_neg zc, if_pos za] using za
      · simpa only [if_neg zc, if_neg za] using (sides z zc).resolve_left za
  have lower (z : U) : fold l r le_rfl le_rfl z ≤ fold a b la rb z := by
    change (if val z ≤ c then val z else if val z ≤ a then l else r) ≤
      (if val z ≤ c then val z else if val z ≤ a then a else b)
    by_cases zc : val z ≤ c
    · simp only [if_pos zc, le_refl]
    · by_cases za : val z ≤ a <;> simp [zc,za,la,rb]
  have endAt (z : U) : fold l r le_rfl le_rfl z ≤ OrderHom.const U c z := by
    change (if val z ≤ c then val z else if val z ≤ a then l else r) ≤ c
    by_cases zc : val z ≤ c
    · simpa only [if_pos zc] using zc
    · by_cases za : val z ≤ a <;> simp [zc,za,lc,rc]
  have hom := (lowerSet_homotopic_of_pointwise_le source (fold a b la rb) rise).trans
    ((lowerSet_homotopic_of_pointwise_le _ _ lower).symm.trans
      (lowerSet_homotopic_of_pointwise_le _ _ endAt))
  refine ⟨IsLowerSet.isOpen_iff_isLowerSet.mpr (fun x y le h => h.imp le.trans (fun j => j.imp le.trans le.trans)),
    WithLowerSet.toLowerSet c, ?_⟩
  exact (Homotopic.refl (liftToLowerSubspace U)).hcomp hom

/-- A categorical chart containing three distinct maxima replaces their
three individual principal lower opens. -/
theorem cover_two_fewer_of_categorical_triple {P : Type*} [PartialOrder P] [Fintype P]
    {a b c : P} (aMax : IsMax a) (bMax : IsMax b) (cMax : IsMax c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (triple : IsCategoricalOpen (tripleOpen a b c)) :
    HasCategoricalOpenCover (WithLowerSet P) ((maxima P).card - 2) := by
  classical
  let s := ((maxima P).erase b).erase c
  have cb : c ∈ (maxima P).erase b := Finset.mem_erase.mpr ⟨bc.symm,mem_maxima.mpr cMax⟩
  have size : s.card = (maxima P).card - 2 := by
    rw [Finset.card_erase_of_mem cb, Finset.card_erase_of_mem (mem_maxima.mpr bMax)]
    omega
  let labels : s ≃ Fin ((maxima P).card - 2) :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans size)
  let charts (i : Fin ((maxima P).card - 2)) :=
    if (labels.symm i).val = a then tripleOpen a b c
    else Iic (WithLowerSet.toLowerSet (labels.symm i).val)
  refine ⟨charts, ?_, ?_⟩
  · intro i
    by_cases atA : (labels.symm i).val = a
    · simpa only [charts, if_pos atA] using triple
    · simpa only [charts, if_neg atA] using
        DiscreteMaxima.principal_lower_categorical (WithLowerSet.toLowerSet (labels.symm i).val)
  · intro x
    obtain ⟨q, hx, maximaOfSet⟩ := (Set.toFinite (Ici x.ofLowerSet)).exists_maximalFor id _ ⟨x.ofLowerSet, le_rfl⟩
    have qMax : IsMax q := fun _ h => maximaOfSet (hx.trans h) h
    let j := labels ⟨a, Finset.mem_erase.mpr ⟨ac,Finset.mem_erase.mpr ⟨ab,mem_maxima.mpr aMax⟩⟩⟩
    have hj : (labels.symm j).val = a := by simp [j]
    by_cases qb : q = b
    · exact ⟨j, by simpa only [charts, if_pos hj] using (show x ∈ tripleOpen a b c from Or.inr (Or.inl (qb ▸ hx)))⟩
    by_cases qc : q = c
    · exact ⟨j, by simpa only [charts, if_pos hj] using (show x ∈ tripleOpen a b c from Or.inr (Or.inr (qc ▸ hx)))⟩
    · let i := labels ⟨q,Finset.mem_erase.mpr ⟨qc,Finset.mem_erase.mpr ⟨qb,mem_maxima.mpr qMax⟩⟩⟩
      have hi : (labels.symm i).val = q := by simp [i]
      refine ⟨i,?_⟩
      by_cases qa : q = a
      · simpa only [charts, hi, if_pos qa] using (show x ∈ tripleOpen a b c from Or.inl (qa ▸ hx))
      · simpa only [charts, hi, if_neg qa] using (show x ∈ Iic (WithLowerSet.toLowerSet q) from hx)

#print axioms categorical_triple_of_shared_overlap
#print axioms cover_two_fewer_of_categorical_triple

end FiniteTopology.R139TwoMiddle
