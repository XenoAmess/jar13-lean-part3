module

public import FiniteTopologyR865DeepSixRepeatedMiddleLayout
public import FiniteTopologyR865DeepSixOriginalTightColumnOverlap
import all FiniteTopologyR490ArchivedCoverGate
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.Layout

open Topology ContinuousMap ObstructionStructure
open R490FloorChecks.CoverGate
open private R490FloorChecks.CoverGate.exists_two_covers from FiniteTopologyR490ArchivedCoverGate

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

variable {P : Type*} [Fintype P] [PartialOrder P]

theorem other_peak_above_mid (g : Layout P 4 6) (clean : NoBeat P)
    {j : Fin 4} {a : Fin 6} (edge : g.mid j < g.peak a) :
    ∃ b : Fin 6, a ≠ b ∧ g.mid j < g.peak b := by
  obtain ⟨u, v, uv, hu, hv⟩ := exists_two_covers (g.mid j) ⟨g.peak a, edge⟩ (clean _).1
  obtain ⟨a', rfl⟩ := g.above_mid_is_peak hu.1
  obtain ⟨b', rfl⟩ := g.above_mid_is_peak hv.1
  by_cases same : a = a'
  · refine ⟨b', ?_, hv.1⟩
    intro other
    exact uv (congrArg g.peak (same.symm.trans other))
  · exact ⟨a', same, hu.1⟩

/-- A peak above a middle point also contains the third minimum.
Otherwise a pair of peaks over that middle point has a greatest common
lower point, contradicting tight ordinary category six. -/
theorem outside_minimum_below_peak_with_middle (g : Layout P 4 6) (clean : NoBeat P)
    (maxCount : (maxima P).card = 6)
    (before : HasOrdinaryCategory (WithLowerSet P) 6)
    {i : Fin 3} (corner : i=0 ∨ i=1)
    (contractible : ContractibleSpace (WithUpperSet (g.UpperOfCorner i)))
    {j : Fin 4} {a : Fin 6} (edge : g.mid j < g.peak a) :
    g.low 2 ≤ g.peak a := by
  by_contra apart
  obtain ⟨b, ab, other⟩ := g.other_peak_above_mid clean edge
  have peaksDistinct : g.peak a ≠ g.peak b := fun eq => ab (g.peak_injective eq)
  have common := g.common_contractible_of_shared_mid_without_outside corner contractible
    ab edge other apart
  have union := contractible_pair_union_of_contractible_common_lower common
  have cover := hasCategoricalOpenCover_one_fewer_than_maxima_of_pair
    (g.peak_isMax a) (g.peak_isMax b) peaksDistinct union
  rw [maxCount] at cover
  exact before.2 5 (by decide) cover

theorem peak_has_lower_point (g : Layout P 4 6)
    (connected : ∀ x y, (comparabilitySetoid P).r x y) (j : Fin 6) :
    ∃ p : P, p < g.peak j := by
  by_contra! none
  let cap := g.peak j
  have isolated (p : P) (edge : cap ≤ p ∨ p ≤ cap) : p = cap := by
    rcases edge with upper | lower
    · exact le_antisymm (g.peak_isMax j upper) upper
    · exact (lt_or_eq_of_le lower).elim (fun lt => (none p lt).elim) id
  have fixed {p : P} (walk : Relation.ReflTransGen (fun x y : P => x ≤ y ∨ y ≤ x) cap p) :
      p = cap := by
    induction walk with
    | refl => rfl
    | @tail u v _ edge ih =>
      subst u
      exact isolated v edge
  exact g.mid_ne_peak 0 j (fixed (connected cap (g.mid 0)))

theorem lower_pair_below_every_peak (g : Layout P 4 6) (clean : NoBeat P)
    (connected : ∀ x y, (comparabilitySetoid P).r x y)
    (maxCount : (maxima P).card = 6)
    (before : HasOrdinaryCategory (WithLowerSet P) 6)
    {i j : Fin 3} (cornerI : i=0 ∨ i=1) (cornerJ : j=0 ∨ j=1)
    (others : ∀ k : Fin 3, k=i ∨ k=j ∨ k=2)
    (contractible : ContractibleSpace (WithUpperSet (g.UpperOfCorner i)))
    (a : Fin 6) : g.low j ≤ g.peak a ∧ g.low 2 ≤ g.peak a := by
  by_cases hasMiddle : ∃ k, g.mid k < g.peak a
  · obtain ⟨k, edge⟩ := hasMiddle
    exact ⟨(g.corner_below_mid cornerJ k).le.trans edge.le,
      g.outside_minimum_below_peak_with_middle clean maxCount before cornerI contractible edge⟩
  · have notAbove : ¬ g.low i < g.peak a :=
      fun edge => hasMiddle (g.corner_peak_attaches cornerI contractible edge)
    have only (p : P) (lt : p < g.peak a) : p = g.low j ∨ p = g.low 2 := by
      rcases g.roles p with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rcases others k with rfl | rfl | rfl
        · exact (notAbove lt).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exact (hasMiddle ⟨k,lt⟩).elim
      · exact (lt.not_ge (g.peak_isMax k lt.le)).elim
    obtain ⟨p, lt⟩ := g.peak_has_lower_point connected a
    constructor
    · by_contra absent
      have forced (q : P) (below : q < g.peak a) : q = g.low 2 :=
        (only q below).resolve_left fun same => absent (same ▸ below.le)
      exact (clean (g.peak a)).2
        ⟨g.low 2, (forced p lt) ▸ lt, fun q below => (forced q below).le⟩
    · by_contra absent
      have forced (q : P) (below : q < g.peak a) : q = g.low j :=
        (only q below).resolve_right fun same => absent (same ▸ below.le)
      exact (clean (g.peak a)).2
        ⟨g.low j, (forced p lt) ▸ lt, fun q below => (forced q below).le⟩

#print axioms other_peak_above_mid
#print axioms outside_minimum_below_peak_with_middle
#print axioms lower_pair_below_every_peak

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.Layout
