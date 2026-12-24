module

public import FiniteTopologyR865DeepSixSquareWithMiddleAntichain
public import FiniteTopologyR865DeepSixThreeMinimumExclusivePeaks

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle

open Topology
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

/-- Two peaks incident to a middle antichain force four opens when every
incident peak has all three minima, and one minimum misses the middle level. -/
theorem floor_of_incident_peaks_over_middle_antichain {P : Type*} [PartialOrder P]
    (low : Fin 3 ↪ P) (peak : Fin 6 ↪ P) (middle : P → Prop)
    (roles : ∀ q : P, IsMin q ∨ middle q ∨ IsMax q)
    (lows : ∀ j, IsMin (low j)) (highs : ∀ i, IsMax (peak i))
    (middleNotMin : ∀ x, middle x → ¬ IsMin x)
    (middleNotMax : ∀ x, middle x → ¬ IsMax x)
    (middleApart : ∀ {x y}, middle x → middle y → ¬ x<y)
    (outside : Fin 3) (outsideMiddle : ∀ x, middle x → ¬ low outside<x)
    (each : ∀ a, ∃ i j : Fin 3, i≠j ∧ low i<peak a ∧ low j<peak a)
    (all : ∀ a, (∃ x, middle x ∧ x<peak a) → ∀ j, low j<peak a)
    {a c : Fin 6} (different : a≠c)
    (activeA : ∃ x, middle x ∧ x<peak a) (activeC : ∃ x, middle x ∧ x<peak c)
    {b : Nat} (cover : HasCategoricalOpenCover (WithLowerSet P) b) : 4≤b := by
  let active (i : Fin 6) := ∃ x, middle x ∧ x<peak i
  apply floor_of_two_exclusive_peaks_with_three_minima low peak active each ?_ ?_
    different activeA activeC cover
  · intro p q pq activeP U inP inQ
    by_cases activeQ : active q
    · obtain ⟨i,j,apart,_,_⟩ := each q
      obtain ⟨t,distinct⟩ : ∃ t : Fin 3, t≠outside := by
        by_cases same : i=outside
        · exact ⟨j,fun eq => apart (same.trans eq.symm)⟩
        · exact ⟨i,same⟩
      exact no_categorical_pair_with_middle_antichain middle roles (lows t) (lows outside)
        (highs p) (highs q) middleNotMin middleNotMax middleApart
        (fun eq => distinct (low.injective eq)) (fun eq => pq (peak.injective eq))
        (all p activeP t) (all q activeQ t) (all p activeP outside) (all q activeQ outside)
        (Or.inl outsideMiddle) inP inQ
    · obtain ⟨i,j,apart,iq,jq⟩ := each q
      exact no_categorical_pair_with_middle_antichain middle roles (lows i) (lows j)
        (highs p) (highs q) middleNotMin middleNotMax middleApart
        (fun eq => apart (low.injective eq)) (fun eq => pq (peak.injective eq))
        (all p activeP i) iq (all p activeP j) jq
        (Or.inr (fun x here below => activeQ ⟨x,here,below⟩)) inP inQ
  · intro p q i j pq ij _ inactiveQ ip iq jp jq U inP inQ
    exact no_categorical_pair_with_middle_antichain middle roles (lows i) (lows j)
      (highs p) (highs q) middleNotMin middleNotMax middleApart
      (fun eq => ij (low.injective eq)) (fun eq => pq (peak.injective eq))
      ip iq jp jq (Or.inr (fun x here edge => inactiveQ ⟨x,here,edge⟩)) inP inQ

#print axioms floor_of_incident_peaks_over_middle_antichain

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle
