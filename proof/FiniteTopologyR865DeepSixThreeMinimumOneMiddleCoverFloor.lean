module

public import FiniteTopologyR865DeepSixOneMiddleSquareCategoricalObstruction
public import FiniteTopologyR865DeepSixTwoPrincipalContractibleUnion
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle

open Topology
set_option maxRecDepth 22000
set_option maxHeartbeats 2300000

private theorem enumerate_complement_of_two {u v : Fin 3} (different : u≠v) :
    ∃ k : Fin 3, ∀ j : Fin 3, j≠k → j=u ∨ j=v := by
  let pair : Finset (Fin 3) := {u,v}
  have two : pair.card=2 := Finset.card_pair different
  let complement := (Finset.univ : Finset (Fin 3)) \ pair
  have one : complement.card=1 := by
    change ((Finset.univ : Finset (Fin 3)) \ pair).card=1
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,two]
  obtain ⟨k,inside⟩ := Finset.card_pos.mp (by omega : 0 < complement.card)
  have outside : k ∉ pair := (Finset.mem_sdiff.mp inside).2
  have sub : pair ⊆ (Finset.univ : Finset (Fin 3)).erase k := by
    exact fun j found => Finset.mem_erase.mpr ⟨fun eq => outside (eq ▸ found),Finset.mem_univ _⟩
  have same := Finset.eq_of_subset_of_card_le sub (by rw [two,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin])
  refine ⟨k,fun j apart => ?_⟩
  have found : j∈pair := same.symm ▸ Finset.mem_erase.mpr ⟨apart,Finset.mem_univ _⟩
  simpa [pair] using found

/-- In a three-minimum, one-middle, six-peak order, a peak above the middle
shares every minimum and cannot use a categorical chart with another peak.
Two such peaks force four charts because the remaining four each have two
of the three minima. -/
theorem floor_of_two_peaks_above_middle_with_three_minima {P : Type*} [PartialOrder P]
    (low : Fin 3 ↪ P) (peak : Fin 6 ↪ P) (mid : P)
    (roles : ∀ q : P, IsMin q ∨ q=mid ∨ IsMax q)
    (minima : ∀ i, IsMin (low i)) (maxima : ∀ a, IsMax (peak a))
    (middleNotMin : ¬ IsMin mid) (middleNotMax : ¬ IsMax mid)
    {outside : Fin 3} (notBelow : ¬ low outside < mid)
    (each : ∀ a, ∃ i j : Fin 3, i≠j ∧ low i < peak a ∧ low j < peak a)
    (all : ∀ a, mid < peak a → ∀ i : Fin 3, low i < peak a)
    {p q : Fin 6} (distinct : p≠q) (mp : mid < peak p) (mq : mid < peak q)
    {b : Nat} (cover : HasCategoricalOpenCover (WithLowerSet P) b) : 4≤b := by
  classical
  have exclusive {a c : Fin 6} (different : a≠c) (above : mid<peak a)
      {U : Set (WithLowerSet P)} (inA : WithLowerSet.toLowerSet (peak a)∈U)
      (inC : WithLowerSet.toLowerSet (peak c)∈U) : ¬ IsCategoricalOpen U := by
    by_cases cAbove : mid<peak c
    · obtain ⟨i,j,apart,_,_⟩ := each c
      have someOther : ∃ k : Fin 3, k≠outside := by
        by_cases hit : i=outside
        · exact ⟨j,fun eq => apart (hit.trans eq.symm)⟩
        · exact ⟨i,hit⟩
      obtain ⟨k,ne⟩ := someOther
      exact no_categorical_pair_with_one_middle roles (minima k) (minima outside) (maxima a) (maxima c)
        middleNotMin middleNotMax (fun eq => ne (low.injective eq)) (fun eq => different (peak.injective eq))
        (all a above k) (all c cAbove k) (all a above outside) (all c cAbove outside)
        (fun edge => (notBelow edge).elim) inA inC
    · obtain ⟨i,j,apart,ic,jc⟩ := each c
      exact no_categorical_pair_with_one_middle roles (minima i) (minima j) (maxima a) (maxima c)
        middleNotMin middleNotMax (fun eq => apart (low.injective eq)) (fun eq => different (peak.injective eq))
        (all a above i) ic (all a above j) jc (fun _ both => cAbove both.2) inA inC
  let remaining := ((Finset.univ : Finset (Fin 6)).erase p).erase q
  have qIn : q ∈ (Finset.univ : Finset (Fin 6)).erase p :=
    Finset.mem_erase.mpr ⟨distinct.symm,Finset.mem_univ _⟩
  have four : remaining.card=4 := by
    simp only [remaining,Finset.card_erase_of_mem qIn,Finset.card_erase_of_mem (Finset.mem_univ p),
      Finset.card_univ,Fintype.card_fin]
  have ends {a : Fin 6} (kept : a∈remaining) : a≠p ∧ a≠q :=
    ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase kept),Finset.ne_of_mem_erase kept⟩
  have pair : ∃ a c : remaining, a≠c ∧ ∀ {U : Set (WithLowerSet P)},
      WithLowerSet.toLowerSet (peak a.val) ∈ U → WithLowerSet.toLowerSet (peak c.val) ∈ U →
        ¬ IsCategoricalOpen U := by
    by_cases any : ∃ a : remaining, mid<peak a.val
    · obtain ⟨a,ma⟩ := any
      have count : (remaining.erase a.val).card=3 := by rw [Finset.card_erase_of_mem a.property,four]
      obtain ⟨c,kept⟩ := Finset.card_pos.mp (by omega : 0 < (remaining.erase a.val).card)
      have apart := (Finset.ne_of_mem_erase kept).symm
      exact ⟨a,⟨c,Finset.mem_of_mem_erase kept⟩,fun eq => apart (congrArg Subtype.val eq),
        fun inA inC => exclusive apart ma inA inC⟩
    · have choice (a : remaining) : ∃ k : Fin 3, ∀ j : Fin 3, j≠k → low j<peak a.val := by
        obtain ⟨i,j,distinct,ia,ja⟩ := each a.val
        obtain ⟨k,others⟩ := enumerate_complement_of_two distinct
        refine ⟨k,fun l apart => ?_⟩
        rcases others l apart with rfl | rfl
        · exact ia
        · exact ja
      choose color below using choice
      have collision : ∃ a c : remaining, a≠c ∧ color a=color c := by
        by_contra! no
        have injective : Function.Injective color := by
          intro a c h
          by_contra apart
          exact no a c apart h
        have bound := Fintype.card_le_of_injective color injective
        rw [Fintype.card_coe,four,Fintype.card_fin] at bound
        omega
      obtain ⟨a,c,apart,same⟩ := collision
      have others : ∃ i j : Fin 3, i≠j ∧ i≠color a ∧ j≠color a := by
        let rest := (Finset.univ : Finset (Fin 3)).erase (color a)
        have card : rest.card=2 := by simp [rest]
        obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < rest.card)
        have one : (rest.erase i).card=1 := by rw [Finset.card_erase_of_mem hi,card]
        obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < (rest.erase i).card)
        exact ⟨i,j,(Finset.ne_of_mem_erase hj).symm,Finset.ne_of_mem_erase hi,
          Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)⟩
      obtain ⟨i,j,different,hi,hj⟩ := others
      refine ⟨a,c,apart,fun inA inC => no_categorical_pair_with_one_middle roles (minima i) (minima j)
        (maxima a.val) (maxima c.val) middleNotMin middleNotMax (fun eq => different (low.injective eq))
        (fun eq => apart (Subtype.ext (peak.injective eq))) (below a i hi) (below c i (same ▸ hi))
        (below a j hj) (below c j (same ▸ hj)) ?_ inA inC⟩
      exact fun _ both => any ⟨a,both.1⟩
  obtain ⟨a,c,_,incompatible⟩ := pair
  have aEnds := ends a.property
  have cEnds := ends c.property
  let labels : Fin 4 → Fin 6 := Fin.cases p (Fin.cases q (Fin.cases a.val (fun _ => c.val)))
  apply four_points_categorically_separated_require_four (fun i => WithLowerSet.toLowerSet (peak (labels i))) ?_ cover
  intro i j apart U inI inJ
  fin_cases i <;> fin_cases j <;> try exact (apart rfl).elim
  · exact exclusive distinct mp inI inJ
  · exact exclusive aEnds.1.symm mp inI inJ
  · exact exclusive cEnds.1.symm mp inI inJ
  · exact exclusive distinct mp inJ inI
  · exact exclusive aEnds.2.symm mq inI inJ
  · exact exclusive cEnds.2.symm mq inI inJ
  · exact exclusive aEnds.1.symm mp inJ inI
  · exact exclusive aEnds.2.symm mq inJ inI
  · exact incompatible inI inJ
  · exact exclusive cEnds.1.symm mp inJ inI
  · exact exclusive cEnds.2.symm mq inJ inI
  · exact incompatible inJ inI

#print axioms floor_of_two_peaks_above_middle_with_three_minima

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle
