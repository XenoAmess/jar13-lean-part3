module

public import FiniteTopologyR865DeepSixOneMiddleSquareCategoricalObstruction
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle

open Topology ContinuousMap
set_option maxRecDepth 22000
set_option maxHeartbeats 2100000

/-- The square retract still works with several incomparable intermediate
points when either its second minimum misses the entire middle level or its
second peak has no middle predecessor. -/
theorem no_categorical_pair_with_middle_antichain {P : Type*} [PartialOrder P]
    (middle : P → Prop) {a b p q : P}
    (roles : ∀ x : P, IsMin x ∨ middle x ∨ IsMax x)
    (aMin : IsMin a) (bMin : IsMin b) (pMax : IsMax p) (qMax : IsMax q)
    (middleNotMin : ∀ x, middle x → ¬ IsMin x)
    (middleNotMax : ∀ x, middle x → ¬ IsMax x)
    (middleApart : ∀ {x y}, middle x → middle y → ¬ x<y)
    (ab : a≠b) (pq : p≠q) (ap : a<p) (aq : a<q) (bp : b<p) (bq : b<q)
    (separate : (∀ x, middle x → ¬ b<x) ∨ ∀ x, middle x → ¬ x<q)
    {U : Set (WithLowerSet P)} (inP : WithLowerSet.toLowerSet p ∈ U)
    (inQ : WithLowerSet.toLowerSet q ∈ U) : ¬ IsCategoricalOpen U := by
  classical
  let K := CategoryOrder squareOrder
  let embed : K →o P := ⟨fun i => if i.val=0 then a else if i.val=1 then b else if i.val=2 then p else q,by
    intro i j order
    rcases (square_order_iff i j).mp order with rfl | ⟨left,right⟩
    · exact le_rfl
    have li : i.val=0 ∨ i.val=1 := by omega
    have rj : j.val=2 ∨ j.val=3 := by have := j.isLt; omega
    rcases li with h | h <;> rcases rj with k | k
    · simpa [h,k] using ap.le
    · simpa [h,k] using aq.le
    · simpa [h,k] using bp.le
    · simpa [h,k] using bq.le⟩
  let down : Prop := ∀ x, middle x → ¬ b<x
  let center : Fin 4 := if down then 0 else 2
  let code (x : P) : Fin 4 :=
    if IsMin x then (if x=b then 1 else 0) else if middle x then center else if x=q then 3 else 2
  have codeMin {x : P} (minimum : IsMin x) : code x = if x=b then 1 else 0 := by simp [code,minimum]
  have codeMid {x : P} (included : middle x) : code x = center := by simp [code,included,middleNotMin x included]
  have codeMax {x : P} (maximum : IsMax x) (notMin : ¬ IsMin x) : code x = if x=q then 3 else 2 := by
    have out : ¬ middle x := fun h => middleNotMax x h maximum
    simp [code,notMin,out]
  have minSmall {x : P} (minimum : IsMin x) : (code x).val<2 := by rw [codeMin minimum]; split <;> decide
  have maxLarge {x : P} (maximum : IsMax x) (notMin : ¬ IsMin x) : 2≤(code x).val := by
    rw [codeMax maximum notMin]
    split <;> decide
  let retract : P →o K := ⟨code,by
    intro x y le
    apply (square_order_iff _ _).mpr
    rcases lt_or_eq_of_le le with strict | rfl
    · rcases roles x with minX | midX | maxX
      · rcases roles y with minY | midY | maxY
        · exact (strict.not_ge (minY strict.le)).elim
        · by_cases lower : down
          · have differs : x≠b := fun eq => lower y midY (eq ▸ strict)
            exact Or.inl (by simp [codeMin minX,codeMid midY,center,lower,differs] <;> rfl)
          · exact Or.inr ⟨minSmall minX,by simp [codeMid midY,center,lower]⟩
        · exact Or.inr ⟨minSmall minX,maxLarge maxY (fun h => strict.not_ge (h strict.le))⟩
      · rcases roles y with minY | midY | maxY
        · exact (strict.not_ge (minY strict.le)).elim
        · exact (middleApart midX midY strict).elim
        · have notMin : ¬ IsMin y := fun h => strict.not_ge (h strict.le)
          by_cases lower : down
          · exact Or.inr ⟨by simp [codeMid midX,center,lower],maxLarge maxY notMin⟩
          · have avoids : ∀ z, middle z → ¬ z<q := separate.resolve_left lower
            have differs : y≠q := fun eq => avoids x midX (eq ▸ strict)
            exact Or.inl (by simp [codeMid midX,codeMax maxY notMin,center,lower,differs] <;> rfl)
      · exact (strict.not_ge (maxX strict.le)).elim
    · exact Or.inl rfl⟩
  have pNotMin : ¬ IsMin p := fun h => ap.not_ge (h ap.le)
  have qNotMin : ¬ IsMin q := fun h => aq.not_ge (h aq.le)
  have fixed (j : K) : retract (embed j)=j := by
    fin_cases j
    · change code a=(0:Fin 4)
      simp [codeMin aMin,ab]
    · change code b=(1:Fin 4)
      simp [codeMin bMin]
    · change code p=(2:Fin 4)
      simp [codeMax pMax pNotMin,pq]
    · change code q=(3:Fin 4)
      simp [codeMax qMax qNotMin]
  intro categorical
  have lower := IsLowerSet.isOpen_iff_isLowerSet.mp categorical.1
  have inside (j : K) : WithLowerSet.toLowerSet (embed j) ∈ U := by
    fin_cases j
    · exact lower ap.le inP
    · exact lower bp.le inP
    · exact inP
    · exact inQ
  exact not_categorical_of_retract_in_open embed retract fixed inside
    (fun c => square_not_contractible ((contractible_upperSet_iff_lowerSet K).mpr c)) categorical

#print axioms no_categorical_pair_with_middle_antichain

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle
