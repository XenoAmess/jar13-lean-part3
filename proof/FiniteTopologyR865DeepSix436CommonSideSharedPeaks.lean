module

public import FiniteTopologyR865DeepSix436CommonSideLinkStructure
public import FiniteTopologyR865DeepSixTwoPrincipalContractibleUnion
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.SharedPair436

open Topology ObstructionStructure
open scoped BigOperators
set_option maxRecDepth 22000
set_option maxHeartbeats 2300000

variable {P : Type*} [PartialOrder P] [Fintype P]

theorem other_low_nonzero (i : Fin 2 ⊕ Unit) : otherLow i ≠ 0 := by
  rcases i with i | i
  · exact (by decide : (1:Fin 4)≠0)
  · exact (by decide : (2:Fin 4)≠0)

theorem all_middles_not_max (g : SharedPair436 P) (peaks : (maxima P).card=6)
    (i : Fin 2 ⊕ Unit) : ¬ IsMax (g.allMiddle i) := by
  classical
  let embed : Fin 6 ↪ P := ⟨g.peak,g.peak_inj⟩
  let roster := Finset.univ.map embed
  have rosterCard : roster.card=6 := by simp [roster]
  have listed : roster ⊆ maxima P := by
    intro q found
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp found
    exact mem_maxima.mpr (g.maximum a)
  have all : roster = maxima P := Finset.eq_of_subset_of_card_le listed (by rw [rosterCard,peaks])
  intro maximal
  have belongs : g.allMiddle i ∈ roster := all.symm ▸ mem_maxima.mpr maximal
  obtain ⟨a,_,eq⟩ := Finset.mem_map.mp belongs
  exact g.peak_ne_all_middle a i eq

theorem strict_above_middle_is_peak (g : SharedPair436 P) {i : Fin 2 ⊕ Unit} {q : P}
    (edge : g.allMiddle i < q) : ∃ a : Fin 6, q=g.peak a := by
  rcases g.common_roles q with ⟨l,rfl⟩ | ⟨j,rfl⟩ | final
  · exact (edge.not_ge (g.minimum l edge.le)).elim
  · exact (((g.low_below_middle_iff j _).mp edge).elim (g.all_middle_ne_low i 0)
      (g.all_middle_ne_low i (otherLow j))).elim
  · exact final

theorem two_peaks_above_all_middle (g : SharedPair436 P) (clean : NoBeat P)
    (peaks : (maxima P).card=6) (i : Fin 2 ⊕ Unit) :
    ∃ a b : Fin 6, a≠b ∧ g.allMiddle i < g.peak a ∧ g.allMiddle i < g.peak b := by
  obtain ⟨p,strict⟩ := not_isMax_iff.mp (g.all_middles_not_max peaks i)
  obtain ⟨a,rfl⟩ := g.strict_above_middle_is_peak strict
  by_contra! none
  apply (clean (g.allMiddle i)).1
  refine ⟨g.peak a,strict,?_⟩
  intro q edge
  obtain ⟨b,rfl⟩ := g.strict_above_middle_is_peak edge
  have eq : a=b := by
    by_contra different
    exact none a b different strict edge
  exact (congrArg g.peak eq).le

theorem linked_peaks_share_outside_corner (g : SharedPair436 P)
    (link : ContractibleSpace (WithUpperSet g.CommonLink)) (peaks : (maxima P).card=6)
    (before : HasOrdinaryCategory (WithLowerSet P) 6)
    {i : Fin 2 ⊕ Unit} {a b : Fin 6} (distinct : a≠b)
    (toA : g.allMiddle i < g.peak a) (toB : g.allMiddle i < g.peak b) :
    ∃ j : Fin 4, j≠0 ∧ j≠otherLow i ∧ g.low j < g.peak a ∧ g.low j < g.peak b := by
  by_contra! absent
  let Q := {q : P // q≤g.peak a ∧ q≤g.peak b}
  let center : Q := ⟨g.allMiddle i,toA.le,toB.le⟩
  have greatest (q : Q) : q≤center := by
    change q.val ≤ g.allMiddle i
    rcases g.common_roles q.val with ⟨l,eq⟩ | ⟨j,eq⟩ | ⟨c,eq⟩
    · rw [eq]
      by_cases marked : l=0
      · exact ((g.low_below_middle_iff i _).mpr (Or.inl (congrArg g.low marked))).le
      · by_cases partner : l=otherLow i
        · exact ((g.low_below_middle_iff i _).mpr (Or.inr (congrArg g.low partner))).le
        · exact (absent l marked partner
            (lt_of_le_of_ne (eq ▸ q.property.1) (g.peak_ne_low a l).symm)
            (lt_of_le_of_ne (eq ▸ q.property.2) (g.peak_ne_low b l).symm)).elim
    · have ha : g.allMiddle j < g.peak a := lt_of_le_of_ne (eq ▸ q.property.1) (g.peak_ne_all_middle a j).symm
      have hb : g.allMiddle j < g.peak b := lt_of_le_of_ne (eq ▸ q.property.2) (g.peak_ne_all_middle b j).symm
      rw [eq,g.common_link_middle_unique link distinct ha hb toA toB]
    · have ca : g.peak c ≤ g.peak a := eq ▸ q.property.1
      have cb : g.peak c ≤ g.peak b := eq ▸ q.property.2
      exact (distinct (g.peak_inj ((ca.antisymm (g.maximum c ca)).symm.trans
        (cb.antisymm (g.maximum c cb))))).elim
  have common : ContractibleSpace (WithLowerSet Q) := by
    apply (contractible_iff_id_nullhomotopic _).mpr
    refine ⟨WithLowerSet.toLowerSet center,?_⟩
    have collapse : WithLowerSet.map (OrderHom.const Q center) =
        ContinuousMap.const (WithLowerSet Q) (WithLowerSet.toLowerSet center) := by ext q; rfl
    rw [← collapse]
    simpa only [WithLowerSet.map_id] using
      lowerSet_homotopic_of_pointwise_le (OrderHom.id : Q →o Q) (OrderHom.const Q center) greatest
  have fewer := hasCategoricalOpenCover_one_fewer_than_maxima_of_pair
    (g.maximum a) (g.maximum b) (fun eq => distinct (g.peak_inj eq))
    (contractible_pair_union_of_contractible_common_lower common)
  rw [peaks] at fewer
  exact before.2 5 (by decide) fewer

#print axioms two_peaks_above_all_middle
#print axioms linked_peaks_share_outside_corner

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.SharedPair436
