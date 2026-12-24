module

public import FiniteTopologyLSWeakDeletionHighTargetGreatestCommon
public import FiniteTopologyLSMaximalPairCover
import all FiniteTopologyLSWeakDeletionHighTargetThreeMiddle
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenSevenTwoModern

open Topology ObstructionStructure

/-- When the ordinary cover is tight, the two-minima three-middle core
has two maxima above all of its middle points. -/
theorem two_maxima_above_all_middle_of_tight_723_core
    {P : Type} [PartialOrder P] [Fintype P] (clean : NoBeat P)
    (twoMin : (minima P).card = 2) (threeMid : (middle P).card = 3)
    (ordinary : HasOrdinaryCategory (WithLowerSet P) (maxima P).card) :
    ∃ a b : P, a ≠ b ∧ IsMax a ∧ IsMax b ∧
      ∀ {m : P}, IsMiddle m → m < a ∧ m < b := by
  classical
  have incomparable {i j : P} (im : IsMiddle i) (jm : IsMiddle j) : ¬ i < j :=
    middle_incomparable_of_two_minima_at_most_three_middle clean twoMin.le threeMid.le im jm
  have minBelow {p m : P} (pm : IsMin p) (mm : IsMiddle m) : p < m :=
    every_minimum_below_of_two_minima clean twoMin.le pm mm.1
  have topOfMiddle {i z : P} (im : IsMiddle i) (iz : i < z) : IsMax z := by
    by_contra nonMax
    exact incomparable im ⟨fun small => small.not_lt iz,nonMax⟩ iz
  have secondBelow {m p : P} (mm : IsMiddle m) (mp : m < p) :
      ∃ j : P, IsMiddle j ∧ j ≠ m ∧ j < p := by
    obtain ⟨j, jp, gap⟩ : ∃ j, j < p ∧ ¬ j ≤ m := by
      by_contra! greatest
      exact (clean p).2 ⟨m,mp,greatest⟩
    exact ⟨j,⟨fun minimal => gap (minBelow minimal mm).le,fun max => max.not_lt jp⟩,
      fun eq => gap eq.le,jp⟩
  have notUniqueCommon {p q m : P} (pm : IsMax p) (qm : IsMax q)
      (pq : p ≠ q) (mm : IsMiddle m) (mp : m < p) (mq : m < q)
      (only : ∀ j, IsMiddle j → j < p → j < q → j = m) : False := by
    have greatest (j : P) (jp : j ≤ p) (jq : j ≤ q) : j ≤ m := by
      have jp' : j < p := lt_of_le_of_ne jp (fun eq => pq (le_antisymm (eq ▸ jq) (pm (eq ▸ jq))))
      have jq' : j < q := lt_of_le_of_ne jq (fun eq => pq (le_antisymm (qm (eq ▸ jp)) (eq ▸ jp)))
      by_cases minimum : IsMin j
      · exact (minBelow minimum mm).le
      · exact (only j ⟨minimum,fun max => max.not_lt jp'⟩ jp' jq').le
    have contract := contractible_pair_union_of_greatest_common_lower mp.le mq.le greatest
    have fewer := hasCategoricalOpenCover_one_fewer_than_maxima_of_pair pm qm pq contract
    have pos : 0 < (maxima P).card := Finset.card_pos.mpr ⟨p,mem_maxima.mpr pm⟩
    exact ordinary.2 _ (by omega) fewer
  have twoAbove {i : P} (im : IsMiddle i) :
      ∃ a b, i < a ∧ i < b ∧ a ≠ b := by
    obtain ⟨a, ia⟩ := not_isMax_iff.mp im.2
    obtain ⟨b, ib, gap⟩ : ∃ b, i < b ∧ ¬ a ≤ b := by
      by_contra! least
      exact (clean i).1 ⟨a,ia,least⟩
    exact ⟨a,b,ia,ib,fun eq => gap eq.le⟩
  by_cases someSupport : ∃ p i k : P, IsMiddle i ∧ IsMiddle k ∧ i < p ∧ ¬ k < p
  · obtain ⟨p,i,k,im,km,ip,kp⟩ := someSupport
    obtain ⟨j,jm,ji,jp⟩ := secondBelow im ip
    have ik : i ≠ k := fun eq => kp (eq ▸ ip)
    have jk : j ≠ k := fun eq => kp (eq ▸ jp)
    have listed : ({i,j,k} : Finset P) = middle P := by
      apply Finset.eq_of_subset_of_card_le
      · intro z found
        simp only [Finset.mem_insert,Finset.mem_singleton] at found
        rcases found with rfl | rfl | rfl
        · exact mem_middle.mpr im
        · exact mem_middle.mpr jm
        · exact mem_middle.mpr km
      · simp [threeMid,ji.symm,ik,jk]
    have casesMiddle {m : P} (mm : IsMiddle m) : m = i ∨ m = j ∨ m = k := by
      have found := mem_middle.mpr mm
      rw [← listed] at found
      simpa only [Finset.mem_insert,Finset.mem_singleton] using found
    have forces {q : P} (kq : k < q) : ∀ {m : P}, IsMiddle m → m < q := by
      have pq : p ≠ q := fun eq => kp (eq.symm ▸ kq)
      have imq : i < q := by
        by_contra iq
        obtain ⟨l,lm,lk,lq⟩ := secondBelow km kq
        have lj : l = j := (casesMiddle lm).resolve_left (fun eq => iq (eq ▸ lq)) |>.resolve_right lk
        exact notUniqueCommon (topOfMiddle im ip) (topOfMiddle km kq) pq jm jp (lj ▸ lq)
          (fun m mm mp mq => (casesMiddle mm).resolve_left (fun eq => iq (eq ▸ mq)) |>.resolve_right (fun eq => kp (eq ▸ mp)))
      have jmq : j < q := by
        by_contra jq
        exact notUniqueCommon (topOfMiddle jm jp) (topOfMiddle km kq) pq im ip imq
          (fun m mm mp mq => (casesMiddle mm).resolve_right (fun h =>
            h.elim (fun eq => jq (eq ▸ mq)) (fun eq => kp (eq ▸ mp))))
      intro m mm
      rcases casesMiddle mm with rfl | rfl | rfl <;> assumption
    obtain ⟨a,b,ka,kb,ab⟩ := twoAbove km
    exact ⟨a,b,ab,topOfMiddle km ka,topOfMiddle km kb,fun mm => ⟨forces ka mm,forces kb mm⟩⟩
  · obtain ⟨i, im⟩ := Finset.card_pos.mp (show 0 < (middle P).card by omega)
    obtain ⟨a,b,ia,ib,ab⟩ := twoAbove (mem_middle.mp im)
    have forces {p : P} (ip : i < p) {m : P} (mm : IsMiddle m) : m < p := by
      by_contra no
      exact someSupport ⟨p,i,m,mem_middle.mp im,mm,ip,no⟩
    exact ⟨a,b,ab,topOfMiddle (mem_middle.mp im) ia,topOfMiddle (mem_middle.mp im) ib,
      fun mm => ⟨forces ia mm,forces ib mm⟩⟩

#print axioms two_maxima_above_all_middle_of_tight_723_core

end FiniteTopology.WeakTwoThirteenSevenTwoModern
