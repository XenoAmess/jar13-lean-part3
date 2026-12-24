module

public import FiniteTopologyR865DeepSixRepeatedMiddleSourceFloor
public import FiniteTopologyR865DeepSixRepeatedMiddleSevenPeakComb
public import FiniteTopologyR865DeepSixRepeatedMiddleFourGoodRetract
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.Layout

open Topology ObstructionStructure

set_option maxRecDepth 24000
set_option maxHeartbeats 2300000

variable {P : Type*} [PartialOrder P] [Fintype P]

theorem repeated_middle_seven_peak_target_floor (g : Layout P 3 7) (clean : NoBeat P)
    (connected : ∀ x y, (comparabilitySetoid P).r x y)
    (peakCount : (maxima P).card = 7)
    (before : HasOrdinaryCategory (WithLowerSet P) 6)
    (mark : P) (weak : IsWeakPoint mark) {b : Nat}
    (after : HasCategoricalOpenCover (WithLowerSet {p : P // p ≠ mark}) b) :
    4 ≤ b := by
  rcases g.roles mark with ⟨i,rfl⟩ | ⟨j,rfl⟩ | ⟨a,rfl⟩
  · have corner : i = 0 ∨ i = 1 := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (g.outside_minimum_not_weak clean weak).elim
    have upper : ContractibleSpace (WithUpperSet (g.UpperOfCorner i)) := by
      rcases weak with lower | upper
      · exact (g.lower_contractible_forbids_min i lower).elim
      · exact upper
    have supportFloor (j : Fin 3) (ij : i≠j) (cornerJ : j=0 ∨ j=1)
        (others : ∀ a : Fin 3, a=i ∨ a=j ∨ a=2) : 4 ≤ b := by
      obtain ⟨choose, good⟩ := g.four_peaks_contain_outside_minimum clean connected
        peakCount before corner cornerJ others upper
      have both (a : Fin 4) : g.low j ≤ g.peak (choose a) ∧ g.low 2 ≤ g.peak (choose a) :=
        ⟨g.good_peak_contains_other_corner clean corner cornerJ others upper (choose a) (good a), good a⟩
      exact g.corner_target_floor_of_four_good_peaks ij corner cornerJ others choose both after
    rcases corner with rfl | rfl
    · exact supportFloor 1 (by decide) (Or.inr rfl) (by intro a; fin_cases a <;> decide)
    · exact supportFloor 0 (by decide) (Or.inl rfl) (by intro a; fin_cases a <;> decide)
  · exact (g.middle_not_weak clean j weak).elim
  · have bound : 6 ≤ b + (maximaAbove (g.peak a)).card :=
      ordinary_le_add_maximaAbove_of_deletion (g.peak a) before after
    have count : (maximaAbove (g.peak a)).card = 1 :=
      maximaAbove_card_of_isMax (g.peak_isMax a)
    omega

#print axioms repeated_middle_seven_peak_target_floor

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.Layout
