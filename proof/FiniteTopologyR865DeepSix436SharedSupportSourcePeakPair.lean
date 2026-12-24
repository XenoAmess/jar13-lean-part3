module

public import FiniteTopologyR865DeepSix436SharedSupportPairLayout
public import FiniteTopologyR865DeepSixTwoPrincipalContractibleUnion

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.SharedPair436

open Topology ObstructionStructure

variable {P : Type*} [PartialOrder P] [Fintype P]

theorem same_foot_peak_pair_without_fourth_minimum (g : SharedPair436 P)
    (link : ContractibleSpace (WithUpperSet g.Link))
    (peaks : (maxima P).card=6) (before : HasOrdinaryCategory (WithLowerSet P) 6)
    (i : Fin 2) {p q : Fin 6} (distinct : p≠q)
    (onP : g.foot i < g.peak p) (onQ : g.foot i < g.peak q)
    (noFourth : ¬ (g.low 3 ≤ g.peak p ∧ g.low 3 ≤ g.peak q)) :
    (g.low 2 ≤ g.peak p ∧ g.low 2 ≤ g.peak q) ∧
      ¬ (g.third ≤ g.peak p ∧ g.third ≤ g.peak q) := by
  let B := {z : P // z ≤ g.peak p ∧ z ≤ g.peak q}
  let foot : B := ⟨g.foot i,onP.le,onQ.le⟩
  have above0 := (g.below_pair i (g.low 0)).mpr (Or.inl rfl)
  have above1 := (g.below_pair i (g.low 1)).mpr (Or.inr rfl)
  let zero : B := ⟨g.low 0,above0.le.trans onP.le,above0.le.trans onQ.le⟩
  have otherFoot (j : Fin 2) (apart : j≠i) (p' : g.foot j ≤ g.peak p)
      (q' : g.foot j ≤ g.peak q) : False := by
    have pStrict := lt_of_le_of_ne p' (g.peak_ne_foot p j).symm
    have qStrict := lt_of_le_of_ne q' (g.peak_ne_foot q j).symm
    fin_cases i <;> fin_cases j
    · exact apart rfl
    · exact g.no_two_peaks_above_both_feet link distinct onP pStrict onQ qStrict
    · exact g.no_two_peaks_above_both_feet link distinct pStrict onP qStrict onQ
    · exact apart rfl
  have types (z : B) : z.val=g.low 0 ∨ z.val=g.low 1 ∨ z.val=g.low 2 ∨
      z.val=g.foot i ∨ z.val=g.third := by
    rcases g.roles z.val with ⟨j,eq⟩ | ⟨j,eq⟩ | eq | ⟨j,eq⟩
    · fin_cases j
      · exact Or.inl eq
      · exact Or.inr (Or.inl eq)
      · exact Or.inr (Or.inr (Or.inl eq))
      · exact (noFourth ⟨eq ▸ z.property.1,eq ▸ z.property.2⟩).elim
    · by_cases same : j=i
      · exact Or.inr (Or.inr (Or.inr (Or.inl (same ▸ eq))))
      · exact (otherFoot j same (eq ▸ z.property.1) (eq ▸ z.property.2)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr eq)))
    · have toP : g.peak j ≤ g.peak p := eq ▸ z.property.1
      have toQ : g.peak j ≤ g.peak q := eq ▸ z.property.2
      have jp := toP.antisymm (g.maximum j toP)
      have jq := toQ.antisymm (g.maximum j toQ)
      exact (distinct (g.peak_inj (jp.symm.trans jq))).elim
  have impossible (contracted : ContractibleSpace (WithLowerSet B)) : False := by
    have narrowed := hasCategoricalOpenCover_one_fewer_than_maxima_of_pair
      (g.maximum p) (g.maximum q) (fun eq => distinct (g.peak_inj eq))
      (contractible_pair_union_of_contractible_common_lower contracted)
    rw [peaks] at narrowed
    exact before.2 5 (by decide) narrowed
  have thirdAboveZero := (g.below_third (g.low 0)).mpr (Or.inl rfl)
  have thirdAboveTwo := (g.below_third (g.low 2)).mpr (Or.inr rfl)
  constructor
  · by_contra absent
    have all (z : B) : z ≤ foot := by
      change z.val ≤ g.foot i
      rcases types z with x | y | two | core | third
      · exact x.symm ▸ above0.le
      · exact y.symm ▸ above1.le
      · exact (absent ⟨two ▸ z.property.1,two ▸ z.property.2⟩).elim
      · exact core.le
      · have toP : g.third ≤ g.peak p := by simpa only [third] using z.property.1
        have toQ : g.third ≤ g.peak q := by simpa only [third] using z.property.2
        exact (absent ⟨thirdAboveTwo.le.trans toP,thirdAboveTwo.le.trans toQ⟩).elim
    exact impossible (contractible_two_principal_when_common_has_top
      (left:=foot) (right:=foot) (center:=foot) (fun z => Or.inl (all z))
      le_rfl le_rfl (fun z _ _ => all z))
  · intro both
    let third : B := ⟨g.third,both⟩
    have covered (z : B) : z≤foot ∨ z≤third := by
      rcases types z with x | y | two | core | extra
      · exact Or.inl (show z.val ≤ g.foot i from x.symm ▸ above0.le)
      · exact Or.inl (show z.val ≤ g.foot i from y.symm ▸ above1.le)
      · exact Or.inr (show z.val ≤ g.third from two.symm ▸ thirdAboveTwo.le)
      · exact Or.inl (show z.val ≤ g.foot i from core.le)
      · exact Or.inr (show z.val ≤ g.third from extra.le)
    have commonTop (z : B) (toFoot : z≤foot) (toThird : z≤third) : z≤zero := by
      change z.val ≤ g.foot i at toFoot
      change z.val ≤ g.third at toThird
      change z.val ≤ g.low 0
      by_cases zeq : z.val=g.foot i
      · have lt : g.foot i < g.third :=
          lt_of_le_of_ne (zeq ▸ toThird)
            (fun h => Sum.inl_ne_inr (Sum.inl.inj (Sum.inr.inj (g.point.injective h))))
        exact (((g.below_third _).mp lt).elim (g.foot_ne_low i 0) (g.foot_ne_low i 2)).elim
      · have strict : z.val<g.foot i := lt_of_le_of_ne toFoot zeq
        rcases (g.below_pair i _).mp strict with x | y
        · exact x.le
        · have belowThird : g.low 1 ≤ g.third := by simpa only [y] using toThird
          have lowThird := (g.below_third _).mp (lt_of_le_of_ne belowThird (g.third_ne_low 1).symm)
          rcases lowThird with eq | eq
          · exact ((by decide : (1:Fin 4)≠0) (g.low_inj eq)).elim
          · exact ((by decide : (1:Fin 4)≠2) (g.low_inj eq)).elim
    exact impossible (contractible_two_principal_when_common_has_top covered
      (show zero ≤ foot from above0.le) (show zero ≤ third from thirdAboveZero.le) commonTop)

#print axioms same_foot_peak_pair_without_fourth_minimum

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.SharedPair436
