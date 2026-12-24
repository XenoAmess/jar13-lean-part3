module

public import FiniteTopologyR865DeepSix436FlatExtraMinimumLayout
public import FiniteTopologyR865DeepSixRepeatedMiddleFourMinimumCommonOutside
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.FlatExtra436

open Topology ObstructionStructure
set_option maxRecDepth 22000
set_option maxHeartbeats 2300000

variable {P : Type*} [PartialOrder P] [Fintype P]

theorem two_peaks_above_middle (g : FlatExtra436 P) (clean : NoBeat P) (i : Fin 3) :
    ∃ a b : Fin 6, a≠b ∧ g.mid i < g.peak a ∧ g.mid i < g.peak b := by
  obtain ⟨q,strict⟩ := not_isMax_iff.mp (g.middleNotMax i)
  obtain ⟨a,rfl⟩ := g.above_middle_is_peak strict
  by_contra! none
  apply (clean (g.mid i)).1
  refine ⟨g.peak a,strict,?_⟩
  intro p above
  obtain ⟨b,rfl⟩ := g.above_middle_is_peak above
  have equal : a=b := by
    by_contra different
    exact none a b different strict above
  exact (congrArg g.peak equal).le

theorem linked_peaks_share_low_outside_middle (g : FlatExtra436 P)
    {c : Fin 4} (corner : c=0 ∨ c=1) (upper : ContractibleSpace (WithUpperSet (g.Link c)))
    (peaks : (maxima P).card=6) (before : HasOrdinaryCategory (WithLowerSet P) 6)
    {a b : Fin 6} (distinct : a≠b) {i : Fin 3} (ia : g.mid i < g.peak a) (ib : g.mid i < g.peak b) :
    ∃ l : Fin 4, ¬ g.low l < g.mid i ∧ g.low l < g.peak a ∧ g.low l < g.peak b := by
  by_contra! absent
  let Q := {q : P // q≤g.peak a ∧ q≤g.peak b}
  let center : Q := ⟨g.mid i,ia.le,ib.le⟩
  have allBelow (q : Q) : q≤center := by
    change q.val≤g.mid i
    rcases g.roles q.val with ⟨l,eq⟩ | ⟨j,eq⟩ | ⟨p,eq⟩
    · have ha : g.low l < g.peak a := lt_of_le_of_ne (eq ▸ q.property.1) (g.peak_ne_low a l).symm
      have hb : g.low l < g.peak b := lt_of_le_of_ne (eq ▸ q.property.2) (g.peak_ne_low b l).symm
      have inside : g.low l < g.mid i := by
        by_contra out
        exact absent l out ha hb
      exact eq.symm ▸ inside.le
    · have ja : g.mid j < g.peak a := lt_of_le_of_ne (eq ▸ q.property.1) (g.peak_ne_mid a j).symm
      have jb : g.mid j < g.peak b := lt_of_le_of_ne (eq ▸ q.property.2) (g.peak_ne_mid b j).symm
      rw [eq,g.link_common_middle_unique corner upper distinct ja jb ia ib]
    · have pa : g.peak p ≤ g.peak a := eq ▸ q.property.1
      have pb : g.peak p ≤ g.peak b := eq ▸ q.property.2
      exact (distinct (g.peak_inj ((pa.antisymm (g.maximum p pa)).symm.trans
        (pb.antisymm (g.maximum p pb))))).elim
  have common : ContractibleSpace (WithLowerSet Q) := by
    apply (contractible_iff_id_nullhomotopic _).mpr
    refine ⟨WithLowerSet.toLowerSet center,?_⟩
    have collapse : WithLowerSet.map (OrderHom.const Q center) =
        ContinuousMap.const (WithLowerSet Q) (WithLowerSet.toLowerSet center) := by ext x; rfl
    rw [← collapse]
    simpa only [WithLowerSet.map_id] using
      lowerSet_homotopic_of_pointwise_le (OrderHom.id : Q →o Q) (OrderHom.const Q center) allBelow
  have fewer := hasCategoricalOpenCover_one_fewer_than_maxima_of_pair
    (g.maximum a) (g.maximum b) (fun eq => distinct (g.peak_inj eq))
    (contractible_pair_union_of_contractible_common_lower common)
  rw [peaks] at fewer
  exact before.2 5 (by decide) fewer

theorem another_peak_over_middle (g : FlatExtra436 P) (clean : NoBeat P) {i : Fin 3} {a : Fin 6} :
    ∃ b : Fin 6, a≠b ∧ g.mid i < g.peak b := by
  obtain ⟨p,q,different,left,right⟩ := g.two_peaks_above_middle clean i
  by_cases same : a=p
  · exact ⟨q,fun h => different (same.symm.trans h),right⟩
  · exact ⟨p,same,left⟩

theorem third_peak_has_fourth_minimum (g : FlatExtra436 P) (clean : NoBeat P)
    {c : Fin 4} (corner : c=0 ∨ c=1) (upper : ContractibleSpace (WithUpperSet (g.Link c)))
    (peaks : (maxima P).card=6) (before : HasOrdinaryCategory (WithLowerSet P) 6) {a : Fin 6}
    (over : g.mid 2 < g.peak a) : g.low 3 < g.peak a := by
  obtain ⟨b,different,other⟩ := g.another_peak_over_middle clean (i:=2) (a:=a)
  obtain ⟨l,outside,la,_⟩ := g.linked_peaks_share_low_outside_middle corner upper peaks before different over other
  fin_cases l
  · exact (outside ((g.below_third _).mpr (Or.inl rfl))).elim
  · exact (outside ((g.below_third _).mpr (Or.inr (Or.inl rfl)))).elim
  · exact (outside ((g.below_third _).mpr (Or.inr (Or.inr rfl)))).elim
  · exact la

theorem peak_above_two_remaining_minima (g : FlatExtra436 P) (clean : NoBeat P)
    (connected : ∀ p q, (comparabilitySetoid P).r p q)
    {c d : Fin 4} (corner : c=0 ∨ c=1) (other : d=0 ∨ d=1) (distinct : c≠d)
    (upper : ContractibleSpace (WithUpperSet (g.Link c)))
    (peaks : (maxima P).card=6) (before : HasOrdinaryCategory (WithLowerSet P) 6) (a : Fin 6) :
    ∃ l r : Fin 4, l≠r ∧ l≠c ∧ r≠c ∧ g.low l < g.peak a ∧ g.low r < g.peak a := by
  by_cases marked : g.low c < g.peak a
  · obtain ⟨i,_,ia⟩ := g.link_peak_has_middle upper (g.corner_below_middle corner 2) marked
    obtain ⟨b,different,ib⟩ := g.another_peak_over_middle clean (i:=i) (a:=a)
    obtain ⟨l,outside,la,_⟩ := g.linked_peaks_share_low_outside_middle corner upper peaks before different ia ib
    exact ⟨d,l,fun eq => outside (eq ▸ g.corner_below_middle other i),distinct.symm,
      fun eq => outside (eq.symm ▸ g.corner_below_middle corner i), (g.corner_below_middle other i).trans ia,la⟩
  · letI : Nontrivial P := ⟨⟨g.low 0,g.low 1,fun h => (by decide : (0:Fin 4)≠1) (g.low_inj h)⟩⟩
    have notMin : ¬ IsMin (g.peak a) := fun minimum =>
      not_isolated_of_connected (g.low 0) (fun p => connected p _) (g.peak a) ⟨minimum,g.maximum a⟩
    obtain ⟨p,q,apart,pMin,qMin,pa,qa⟩ := exists_two_minima_below clean notMin
    have form (w : P) (min : IsMin w) (below : w < g.peak a) : ∃ j, j≠c ∧ w=g.low j := by
      rcases g.roles w with ⟨j,rfl⟩ | ⟨i,rfl⟩ | ⟨p,rfl⟩
      · exact ⟨j,fun eq => marked (eq ▸ below),rfl⟩
      · have lower := g.corner_below_middle corner i
        exact (lower.not_ge (min lower.le)).elim
      · exact (below.not_ge (g.maximum p below.le)).elim
    obtain ⟨l,lNe,rfl⟩ := form p pMin pa
    obtain ⟨r,rNe,rfl⟩ := form q qMin qa
    exact ⟨l,r,fun eq => apart (congrArg g.low eq),lNe,rNe,pa,qa⟩

#print axioms third_peak_has_fourth_minimum
#print axioms peak_above_two_remaining_minima

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.FlatExtra436
