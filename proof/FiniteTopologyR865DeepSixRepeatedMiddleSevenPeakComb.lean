module

public import FiniteTopologyR865DeepSixRepeatedMiddleLayout
public import FiniteTopologyR865DeepSixOriginalDisjointColumnPairs
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.Layout

open Topology ObstructionStructure

set_option maxRecDepth 23000
set_option maxHeartbeats 2200000

variable {P : Type*} [PartialOrder P] [Fintype P]

theorem peak_has_lower_point_general {t k : Nat} (g : Layout P t k)
    (connected : ∀ x y, (comparabilitySetoid P).r x y) (j : Fin k) :
    ∃ p : P, p < g.peak j := by
  by_contra none
  let cap := g.peak j
  have isolated (p : P) (edge : cap ≤ p ∨ p ≤ cap) : p = cap := by
    rcases edge with upper | lower
    · exact le_antisymm (g.peak_isMax j upper) upper
    · exact (lt_or_eq_of_le lower).elim (fun lt => (none ⟨p,lt⟩).elim) id
  have fixed {p : P} (walk : Relation.ReflTransGen (fun x y : P => x ≤ y ∨ y ≤ x) cap p) :
      p = cap := by
    induction walk with
    | refl => rfl
    | @tail u v _ edge ih =>
      subst u
      exact isolated v edge
  exact g.mid_ne_peak g.someMid j (fixed (connected cap (g.mid g.someMid)))

theorem bad_peak_has_two_intermediate_lower_points
    (g : Layout P 3 7) (clean : NoBeat P)
    (connected : ∀ x y, (comparabilitySetoid P).r x y)
    {i j : Fin 3} (cornerI : i=0 ∨ i=1)
    (cornerJ : j=0 ∨ j=1) (others : ∀ k : Fin 3, k=i ∨ k=j ∨ k=2)
    (contractible : ContractibleSpace (WithUpperSet (g.UpperOfCorner i)))
    (a : Fin 7) (missing : ¬ g.low 2 ≤ g.peak a) :
    ∃ u v : Fin 3, u ≠ v ∧ g.mid u < g.peak a ∧ g.mid v < g.peak a := by
  have first : ∃ u, g.mid u < g.peak a := by
    by_contra empty
    have noCorner : ¬ g.low i < g.peak a := fun here =>
      empty (g.corner_peak_attaches cornerI contractible here)
    have only (p : P) (below : p < g.peak a) : p = g.low j := by
      rcases g.roles p with ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
      · rcases others l with rfl | rfl | rfl
        · exact (noCorner below).elim
        · rfl
        · exact (missing below.le).elim
      · exact (empty ⟨l,below⟩).elim
      · exact (below.not_ge (g.peak_isMax l below.le)).elim
    obtain ⟨p,below⟩ := g.peak_has_lower_point_general connected a
    exact (clean (g.peak a)).2 ⟨g.low j, (only p below) ▸ below, fun q h => (only q h).le⟩
  obtain ⟨u,inside⟩ := first
  by_contra none
  have unique (v : Fin 3) (lower : g.mid v < g.peak a) : v = u :=
    Classical.byContradiction (fun apart => none ⟨u,v,fun eq => apart eq.symm,inside,lower⟩)
  apply (clean (g.peak a)).2
  refine ⟨g.mid u,inside,?_⟩
  intro p hp
  rcases g.roles p with ⟨l,rfl⟩ | ⟨l,rfl⟩ | ⟨l,rfl⟩
  · rcases others l with rfl | rfl | rfl
    · exact (g.corner_below_mid cornerI u).le
    · exact (g.corner_below_mid cornerJ u).le
    · exact (missing hp.le).elim
  · rw [unique l hp]
  · exact (hp.not_ge (g.peak_isMax l hp.le)).elim

theorem two_bad_peaks_share_intermediate
    (g : Layout P 3 7) (clean : NoBeat P)
    (connected : ∀ x y, (comparabilitySetoid P).r x y)
    {i j : Fin 3} (cornerI : i=0 ∨ i=1) (cornerJ : j=0 ∨ j=1)
    (others : ∀ k : Fin 3, k=i ∨ k=j ∨ k=2)
    (contractible : ContractibleSpace (WithUpperSet (g.UpperOfCorner i)))
    (a b : Fin 7) (missingA : ¬g.low 2 ≤ g.peak a) (missingB : ¬g.low 2 ≤ g.peak b) :
    ∃ u : Fin 3, g.mid u < g.peak a ∧ g.mid u < g.peak b := by
  obtain ⟨u,v,uv,ua,va⟩ :=
    g.bad_peak_has_two_intermediate_lower_points clean connected cornerI cornerJ others contractible a missingA
  obtain ⟨s,t,st,sb,tb⟩ :=
    g.bad_peak_has_two_intermediate_lower_points clean connected cornerI cornerJ others contractible b missingB
  have finite : ∀ u v s t : Fin 3, u ≠ v → s ≠ t → u=s ∨ u=t ∨ v=s ∨ v=t := by
    decide +kernel
  rcases finite u v s t uv st with rfl | rfl | rfl | rfl
  · exact ⟨_,ua,sb⟩
  · exact ⟨_,ua,tb⟩
  · exact ⟨_,va,sb⟩
  · exact ⟨_,va,tb⟩

theorem no_four_bad_peaks
    (g : Layout P 3 7) (clean : NoBeat P)
    (connected : ∀ x y, (comparabilitySetoid P).r x y)
    (peaks : (maxima P).card = 7) (before : HasOrdinaryCategory (WithLowerSet P) 6)
    {i j : Fin 3} (cornerI : i=0 ∨ i=1) (cornerJ : j=0 ∨ j=1)
    (others : ∀ k : Fin 3, k=i ∨ k=j ∨ k=2)
    (contractible : ContractibleSpace (WithUpperSet (g.UpperOfCorner i)))
    (choose : Fin 4 ↪ Fin 7)
    (bad : ∀ slot : Fin 4, ¬g.low 2 ≤ g.peak (choose slot)) : False := by
  have distinct {a b : Fin 4} (ne : a ≠ b) : g.peak (choose a) ≠ g.peak (choose b) :=
    fun h => ne (choose.injective (g.peak_injective h))
  have pair {a b : Fin 4} (ne : a ≠ b) :
      ContractibleSpace (WithLowerSet {p : P // p ≤ g.peak (choose a) ∨ p ≤ g.peak (choose b)}) := by
    obtain ⟨mid,left,right⟩ :=
      g.two_bad_peaks_share_intermediate clean connected cornerI cornerJ others contractible
        (choose a) (choose b) (bad a) (bad b)
    have common := g.common_contractible_of_shared_mid_without_outside cornerI contractible
      (fun eq => ne (choose.injective eq)) left right (bad a)
    exact contractible_pair_union_of_contractible_common_lower common
  have cover := cover_two_fewer_of_disjoint_contractible_pairs
    (g.peak_isMax (choose 0)) (g.peak_isMax (choose 1))
    (g.peak_isMax (choose 2)) (g.peak_isMax (choose 3))
    (distinct (by decide : (0:Fin 4) ≠ 1)) (distinct (by decide : (0:Fin 4) ≠ 2))
    (distinct (by decide : (0:Fin 4) ≠ 3)) (distinct (by decide : (1:Fin 4) ≠ 2))
    (distinct (by decide : (1:Fin 4) ≠ 3)) (distinct (by decide : (2:Fin 4) ≠ 3))
    (pair (by decide : (0:Fin 4) ≠ 1)) (pair (by decide : (2:Fin 4) ≠ 3))
  rw [peaks] at cover
  exact before.2 5 (by decide) cover

theorem four_peaks_contain_outside_minimum
    (g : Layout P 3 7) (clean : NoBeat P)
    (connected : ∀ x y, (comparabilitySetoid P).r x y)
    (peaks : (maxima P).card = 7) (before : HasOrdinaryCategory (WithLowerSet P) 6)
    {i j : Fin 3} (cornerI : i=0 ∨ i=1) (cornerJ : j=0 ∨ j=1)
    (others : ∀ k : Fin 3, k=i ∨ k=j ∨ k=2)
    (contractible : ContractibleSpace (WithUpperSet (g.UpperOfCorner i))) :
    ∃ choose : Fin 4 ↪ Fin 7, ∀ k : Fin 4, g.low 2 ≤ g.peak (choose k) := by
  classical
  let good := Finset.univ.filter fun a : Fin 7 => g.low 2 ≤ g.peak a
  have large : 4 ≤ good.card := by
    by_contra! small
    let bad := goodᶜ
    have size : bad.card = 7-good.card := by
      simpa [bad] using Finset.card_compl good
    have room : 4 ≤ bad.card := by omega
    let e : bad ≃ Fin bad.card := Fintype.equivFinOfCardEq (Fintype.card_coe bad)
    let select : Fin 4 ↪ Fin 7 :=
      ⟨fun k => (e.symm (k.castLE room)).val, fun a b eq => by
        have h := e.symm.injective (Subtype.ext eq)
        exact Fin.ext (congrArg (fun z : Fin bad.card => z.val) h)⟩
    apply g.no_four_bad_peaks clean connected peaks before cornerI cornerJ others contractible select
    intro k incident
    have stored : select k ∈ bad := (e.symm (k.castLE room)).property
    exact (Finset.mem_compl.mp stored) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,incident⟩)
  let e : good ≃ Fin good.card := Fintype.equivFinOfCardEq (Fintype.card_coe good)
  let select : Fin 4 ↪ Fin 7 :=
    ⟨fun k => (e.symm (k.castLE large)).val, fun a b eq => by
      have h := e.symm.injective (Subtype.ext eq)
      exact Fin.ext (congrArg (fun z : Fin good.card => z.val) h)⟩
  exact ⟨select, fun k => (Finset.mem_filter.mp (e.symm (k.castLE large)).property).2⟩

theorem good_peak_contains_other_corner
    (g : Layout P 3 7) (clean : NoBeat P)
    {i j : Fin 3} (cornerI : i=0 ∨ i=1) (cornerJ : j=0 ∨ j=1)
    (others : ∀ k : Fin 3, k=i ∨ k=j ∨ k=2)
    (contractible : ContractibleSpace (WithUpperSet (g.UpperOfCorner i)))
    (a : Fin 7) (outside : g.low 2 ≤ g.peak a) : g.low j ≤ g.peak a := by
  by_cases hasMiddle : ∃ k, g.mid k < g.peak a
  · obtain ⟨k, edge⟩ := hasMiddle
    exact (g.corner_below_mid cornerJ k).le.trans edge.le
  · have noMarkedCorner : ¬g.low i < g.peak a :=
      fun here => hasMiddle (g.corner_peak_attaches cornerI contractible here)
    by_contra absent
    have only (p : P) (below : p < g.peak a) : p = g.low 2 := by
      rcases g.roles p with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rcases others k with rfl | rfl | rfl
        · exact (noMarkedCorner below).elim
        · exact (absent below.le).elim
        · rfl
      · exact (hasMiddle ⟨k, below⟩).elim
      · exact (below.not_ge (g.peak_isMax k below.le)).elim
    have noEqual : g.low 2 ≠ g.peak a := fun eq => Sum.inl_ne_inr (g.point.injective eq)
    exact (clean (g.peak a)).2
      ⟨g.low 2, lt_of_le_of_ne outside noEqual, fun p below => (only p below).le⟩

#print axioms bad_peak_has_two_intermediate_lower_points
#print axioms no_four_bad_peaks
#print axioms four_peaks_contain_outside_minimum
#print axioms good_peak_contains_other_corner

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.Layout
