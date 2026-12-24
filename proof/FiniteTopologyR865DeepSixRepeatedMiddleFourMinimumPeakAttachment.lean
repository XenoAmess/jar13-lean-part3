module

public import FiniteTopologyR865DeepSixRepeatedMiddleFourMinimumCommonLower
public import FiniteTopologyR865DeepSixOriginalTightColumnOverlap
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.FourMinimumLayout

open Topology ObstructionStructure
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

variable {P : Type*} [PartialOrder P] [Fintype P]

theorem middle_not_weak (g : FourMinimumLayout P) (clean : NoBeat P) (j : Fin 3) :
    ¬ IsWeakPoint (g.mid j) := by
  intro weak
  rcases weak with lower | upper
  · apply (clean (g.mid j)).2
    apply downBeat_of_contractible_antichain_link _ _ lower
    intro a b ab
    change a.val ≤ b.val at ab
    apply Subtype.ext
    rcases (g.below_mid j b.val).mp b.property with left | right
    · change b.val = g.low 0 at left
      rw [left] at ab ⊢
      exact ab.antisymm (g.low_min 0 ab)
    · change b.val = g.low 1 at right
      rw [right] at ab ⊢
      exact ab.antisymm (g.low_min 1 ab)
  · apply (clean (g.mid j)).1
    apply upBeat_of_contractible_antichain_link _ _ upper
    intro a b ab
    obtain ⟨k, peak⟩ := g.above_mid_is_peak a.property
    apply Subtype.ext
    change a.val ≤ b.val at ab
    rw [peak] at ab ⊢
    exact ab.antisymm (g.peak_max k ab)

theorem outside_minimum_not_weak (g : FourMinimumLayout P) (clean : NoBeat P) {i : Fin 4}
    (outside0 : i≠0) (outside1 : i≠1) : ¬ IsWeakPoint (g.low i) := by
  intro weak
  rcases weak with lower | upper
  · obtain ⟨w, _⟩ := (contractible_iff_id_nullhomotopic _).mp lower
    exact w.ofUpperSet.property.not_ge (g.low_min i w.ofUpperSet.property.le)
  · apply (clean (g.low i)).1
    apply upBeat_of_contractible_antichain_link _ _ upper
    intro a b ab
    rcases g.above_corner_is_mid_or_peak a.property with ⟨k,mid⟩ | ⟨k,peak⟩
    · have h : g.low i < g.mid k := mid ▸ a.property
      rcases (g.below_mid k _).mp h with low0 | low1
      · exact (outside0 (g.low_injective low0)).elim
      · exact (outside1 (g.low_injective low1)).elim
    · apply Subtype.ext
      change a.val ≤ b.val at ab
      rw [peak] at ab ⊢
      exact ab.antisymm (g.peak_max k ab)

theorem lower_contractible_forbids_min (g : FourMinimumLayout P) (i : Fin 4)
    (lower : ContractibleSpace (WithUpperSet {y : P // y < g.low i})) : False := by
  obtain ⟨w, _⟩ := (contractible_iff_id_nullhomotopic _).mp lower
  exact w.ofUpperSet.property.not_ge (g.low_min i w.ofUpperSet.property.le)

theorem peak_has_lower_point_general (g : FourMinimumLayout P)
    (connected : ∀ x y, (comparabilitySetoid P).r x y) (j : Fin 6) :
    ∃ p : P, p < g.peak j := by
  by_contra none
  let cap := g.peak j
  have isolated (p : P) (edge : cap ≤ p ∨ p ≤ cap) : p = cap := by
    rcases edge with upper | lower
    · exact le_antisymm (g.peak_max j upper) upper
    · exact (lt_or_eq_of_le lower).elim (fun lt => (none ⟨p,lt⟩).elim) id
  have fixed {p : P} (walk : Relation.ReflTransGen (fun x y : P => x ≤ y ∨ y ≤ x) cap p) :
      p = cap := by
    induction walk with
    | refl => rfl
    | @tail u v _ edge ih =>
      subst u
      exact isolated v edge
  exact g.peak_ne_mid j 0 (fixed (connected cap (g.mid 0))).symm

theorem some_other_peak_above_mid (g : FourMinimumLayout P) (clean : NoBeat P)
    {mid : Fin 3} {a : Fin 6} (attached : g.mid mid < g.peak a) :
    ∃ b : Fin 6, b ≠ a ∧ g.mid mid < g.peak b := by
  by_contra! no
  apply (clean (g.mid mid)).1
  refine ⟨g.peak a,attached,?_⟩
  intro p strict
  obtain ⟨b,rfl⟩ := g.above_mid_is_peak strict
  have same : b=a := by
    by_contra different
    exact no b different strict
  rw [same]

theorem outside_incident_of_middle_incident (g : FourMinimumLayout P) (clean : NoBeat P)
    {i : Fin 4} (corner : i=0 ∨ i=1)
    (contractible : ContractibleSpace (WithUpperSet (g.UpperOfCorner i)))
    (peaks : (maxima P).card = 6) (before : HasOrdinaryCategory (WithLowerSet P) 6)
    {a : Fin 6} {j : Fin 3} (attached : g.mid j < g.peak a) :
    g.low 2 ≤ g.peak a ∨ g.low 3 ≤ g.peak a := by
  by_contra! none
  obtain ⟨b,distinct,other⟩ := g.some_other_peak_above_mid clean attached
  have common := g.common_contractible_of_shared_mid_without_common_outside corner contractible
    distinct.symm attached other (by
      intro c c0 c1 h
      fin_cases c
      · exact c0 rfl
      · exact c1 rfl
      · exact none.1 h.1
      · exact none.2 h.1)
  have reduced := hasCategoricalOpenCover_one_fewer_than_maxima_of_pair
    (g.peak_max a) (g.peak_max b) (fun eq => distinct (g.peak_injective eq).symm)
    (contractible_pair_union_of_contractible_common_lower common)
  rw [peaks] at reduced
  exact before.2 5 (by decide) reduced

theorem two_surviving_minima_below_peak (g : FourMinimumLayout P) (clean : NoBeat P)
    (connected : ∀ x y, (comparabilitySetoid P).r x y)
    {i j : Fin 4} (different : i≠j) (cornerI : i=0 ∨ i=1) (cornerJ : j=0 ∨ j=1)
    (contractible : ContractibleSpace (WithUpperSet (g.UpperOfCorner i)))
    (peaks : (maxima P).card = 6) (before : HasOrdinaryCategory (WithLowerSet P) 6)
    (a : Fin 6) :
    ∃ l r : Fin 4, l≠r ∧ l≠i ∧ r≠i ∧ g.low l < g.peak a ∧ g.low r < g.peak a := by
  by_cases attached : ∃ k, g.mid k < g.peak a
  · obtain ⟨k, hit⟩ := attached
    have left := (g.corner_below_mid cornerJ k).trans hit
    rcases g.outside_incident_of_middle_incident clean cornerI contractible peaks before hit with low2 | low3
    · exact ⟨j,2,(by rcases cornerJ with rfl | rfl <;> decide),different.symm,
        (by rcases cornerI with rfl | rfl <;> decide),left,
        lt_of_le_of_ne low2 (g.peak_ne_low a 2).symm⟩
    · exact ⟨j,3,(by rcases cornerJ with rfl | rfl <;> decide),different.symm,
        (by rcases cornerI with rfl | rfl <;> decide),left,
        lt_of_le_of_ne low3 (g.peak_ne_low a 3).symm⟩
  · have below (p : P) (strict : p < g.peak a) : ∃ l : Fin 4, l≠i ∧ p=g.low l := by
      rcases g.roles p with ⟨l,rfl⟩ | ⟨k,rfl⟩ | ⟨k,rfl⟩
      · refine ⟨l,?_,rfl⟩
        rintro rfl
        exact attached (g.corner_peak_attaches cornerI contractible strict)
      · exact (attached ⟨k,strict⟩).elim
      · exact (strict.not_ge (g.peak_max k strict.le)).elim
    obtain ⟨p,strict⟩ := g.peak_has_lower_point_general connected a
    obtain ⟨l,lNe,rfl⟩ := below p strict
    have second : ∃ p : P, p < g.peak a ∧ p ≠ g.low l := by
      by_contra! none
      exact (clean (g.peak a)).2 ⟨g.low l,strict,fun p hp => (none p hp).le⟩
    obtain ⟨p,strict',neq⟩ := second
    obtain ⟨r,rNe,rfl⟩ := below p strict'
    exact ⟨l,r,fun same => neq (congrArg g.low same.symm),lNe,rNe,strict,strict'⟩

#print axioms middle_not_weak
#print axioms outside_minimum_not_weak
#print axioms outside_incident_of_middle_incident
#print axioms two_surviving_minima_below_peak

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.FourMinimumLayout
