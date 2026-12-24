module

public import FiniteTopologyR865DeepSixRepeatedMiddleSquareObstruction
public import FiniteTopologyR865DeepSixRepeatedMiddleCategoricalIncidences

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle

open Topology ContinuousMap

theorem not_categorical_of_retract_in_open {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (into : Q →o P) (back : P →o Q) (fixed : ∀ z : Q, back (into z) = z)
    {U : Set (WithLowerSet P)} (inside : ∀ z : Q, WithLowerSet.toLowerSet (into z) ∈ U)
    (obstructed : ¬ ContractibleSpace (WithLowerSet Q)) : ¬ IsCategoricalOpen U := by
  rintro ⟨_, anchor, homotopy⟩
  let insert : C(WithLowerSet Q, U) :=
    ⟨fun z => ⟨WithLowerSet.map into z, inside z.ofLowerSet⟩,
      (WithLowerSet.map into).continuous.subtype_mk _⟩
  let forget : C(U, WithLowerSet P) := ⟨Subtype.val, continuous_subtype_val⟩
  let collapse := WithLowerSet.map back
  have idEq : collapse.comp (forget.comp insert) = ContinuousMap.id (WithLowerSet Q) := by
    ext z
    exact WithLowerSet.ofLowerSet.injective (fixed z.ofLowerSet)
  have constantEq : collapse.comp ((const U anchor).comp insert) =
      const (WithLowerSet Q) (collapse anchor) := rfl
  have path := ((Homotopic.refl insert).hcomp homotopy).hcomp (Homotopic.refl collapse)
  change (collapse.comp (forget.comp insert)).Homotopic
    (collapse.comp ((const U anchor).comp insert)) at path
  rw [idEq,constantEq] at path
  exact obstructed ((contractible_iff_id_nullhomotopic _).mpr ⟨collapse anchor,path⟩)

/-- A square obstructs a categorical open in a poset with one intermediate
point if that point cannot force its two apices to agree across both bottom vertices. -/
theorem no_categorical_pair_with_one_middle {P : Type*} [PartialOrder P]
    {a b p q middle : P}
    (roles : ∀ x : P, IsMin x ∨ x=middle ∨ IsMax x)
    (aMin : IsMin a) (bMin : IsMin b) (pMax : IsMax p) (qMax : IsMax q)
    (notMin : ¬ IsMin middle) (notMax : ¬ IsMax middle)
    (ab : a≠b) (pq : p≠q)
    (ap : a<p) (aq : a<q) (bp : b<p) (bq : b<q)
    (separate : b < middle → ¬ (middle < p ∧ middle < q))
    {U : Set (WithLowerSet P)}
    (inP : WithLowerSet.toLowerSet p ∈ U) (inQ : WithLowerSet.toLowerSet q ∈ U) :
    ¬ IsCategoricalOpen U := by
  classical
  let K := CategoryOrder squareOrder
  let embed : K →o P := ⟨fun i => if i.val=0 then a else if i.val=1 then b else if i.val=2 then p else q, by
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
  let highCode : Fin 4 := if middle < q then 3 else 2
  let centerCode : Fin 4 := if b < middle then highCode else 0
  let code (v : P) : Fin 4 :=
    if IsMin v then (if v=b then 1 else 0)
    else if v=middle then centerCode
    else if v=p then 2 else if v=q then 3 else highCode
  have encodeMin (v : P) (minimal : IsMin v) : code v = if v=b then 1 else 0 := by simp [code,minimal]
  have encodeMiddle : code middle = centerCode := by simp [code,notMin]
  have encodePeak (v : P) (maximal : IsMax v) (nonminimal : ¬ IsMin v) :
      code v = if v=p then 2 else if v=q then 3 else highCode := by
    have apart : v≠middle := fun h => notMax (h ▸ maximal)
    simp [code,nonminimal,apart]
  have peakHigh (v : P) (maximal : IsMax v) (nonminimal : ¬ IsMin v) : 2 ≤ (code v).val := by
    rw [encodePeak v maximal nonminimal]
    split
    · decide
    · split <;> simp [highCode] <;> split <;> decide
  let retract : P →o K := ⟨code, by
    intro x y xy
    apply (square_order_iff _ _).mpr
    rcases lt_or_eq_of_le xy with strict | rfl
    · rcases roles x with low | xMiddle | high
      · have small : (code x).val < 2 := by rw [encodeMin x low]; split <;> decide
        rcases roles y with yLow | yMiddle | yHigh
        · exact (strict.not_ge (yLow strict.le)).elim
        · subst y
          rw [encodeMiddle]
          by_cases links : b < middle
          · exact Or.inr ⟨small,by rw [show centerCode = highCode from if_pos links]; unfold highCode; split <;> decide⟩
          · have notB : x≠b := fun h => links (h ▸ strict)
            exact Or.inl (by simp [centerCode,links,encodeMin x low,notB] <;> rfl)
        · exact Or.inr ⟨small,peakHigh y yHigh (fun h => strict.not_ge (h strict.le))⟩
      · subst x
        rcases roles y with yLow | same | yHigh
        · exact (strict.not_ge (yLow strict.le)).elim
        · exact (strict.ne same.symm).elim
        · have nm : ¬ IsMin y := fun h => strict.not_ge (h strict.le)
          rw [encodeMiddle]
          by_cases high : b < middle
          · apply Or.inl
            rw [encodePeak y yHigh nm]
            change centerCode = _
            rw [show centerCode = highCode from if_pos high]
            by_cases yp : y=p
            · have omitQ : ¬middle < q := fun after => separate high ⟨yp ▸ strict,after⟩
              simp [highCode,yp,omitQ]
            · by_cases yq : y=q
              · simp [yp,yq,highCode,pq.symm,(show middle < q from yq ▸ strict)]
              · simp [yp,yq]
          · exact Or.inr ⟨by simp [centerCode,high],peakHigh y yHigh nm⟩
      · exact (strict.not_ge (high strict.le)).elim
    · exact Or.inl rfl⟩
  have pNotMin : ¬ IsMin p := fun h => ap.not_ge (h ap.le)
  have qNotMin : ¬ IsMin q := fun h => aq.not_ge (h aq.le)
  have fixed (i : K) : retract (embed i)=i := by
    fin_cases i
    · change code a=(0 : Fin 4)
      simp [encodeMin a aMin,ab]
    · change code b=(1 : Fin 4)
      simp [encodeMin b bMin]
    · change code p=(2 : Fin 4)
      simp [encodePeak p pMax pNotMin]
    · change code q=(3 : Fin 4)
      simp [encodePeak q qMax qNotMin,pq.symm]
  intro categorical
  have lower := IsLowerSet.isOpen_iff_isLowerSet.mp categorical.1
  have inside (i : K) : WithLowerSet.toLowerSet (embed i) ∈ U := by
    fin_cases i
    · exact lower ap.le inP
    · exact lower bp.le inP
    · exact inP
    · exact inQ
  exact not_categorical_of_retract_in_open embed retract fixed inside
    (fun contractible => square_not_contractible ((contractible_upperSet_iff_lowerSet K).mpr contractible))
    categorical

#print axioms not_categorical_of_retract_in_open
#print axioms no_categorical_pair_with_one_middle

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle
