module

public import FiniteTopologyR865EndpointTable
public import FiniteTopologyR865EndpointNoHighTargetRise
public import FiniteTopologyR865EndpointNoNineResidual

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum

set_option maxRecDepth 30000
set_option maxHeartbeats 0

/-- The R865 negative cells covered by the verified ordinary-rise and
ordinary-nine bounds. -/
def exclusionsOfOrdinaryBounds : Finset ((Nat × Nat) × (Nat × Nat)) :=
  excludedProfiles.filter fun p =>
    (p.1.1 < p.2.1 ∧ 6 ≤ p.2.1) ∨
    (p.1.1 = 9 ∧ p.1.2 = 2) ∨
    (p.1.1 = 9 ∧ p.2.1 < 9 ∧ (p.2.1 < 5 ∨ p.2.2 ≠ 1))

theorem exclusionsOfOrdinaryBounds_card : exclusionsOfOrdinaryBounds.card = 90 := by
  decide +kernel

theorem excludedProfiles_remaining_card :
    (excludedProfiles \ exclusionsOfOrdinaryBounds).card = 51 := by
  decide +kernel

theorem not_realized_of_mem_exclusionsOfOrdinaryBounds {a i b j : Nat}
    (listed : ((a, i), (b, j)) ∈ exclusionsOfOrdinaryBounds) :
    ¬ ConnectedWeakTwoNonDiagonalProfileAt 13 a i b j := by
  have reason := (Finset.mem_filter.mp listed).2
  rcases reason with ⟨rises, high⟩ | ⟨rfl, rfl⟩ | ⟨rfl, drops, failed⟩
  · exact not_realized_rise_high_target rises high
  · exact not_realized_deep_nine_source
  · intro actual
    obtain ⟨low, first⟩ := target_of_strict_drop_from_nine drops actual
    rcases failed with tooLow | tooLate
    · omega
    · exact tooLate first

#print axioms exclusionsOfOrdinaryBounds_card
#print axioms excludedProfiles_remaining_card
#print axioms not_realized_of_mem_exclusionsOfOrdinaryBounds

end FiniteTopology.MarkedOrder.R865EndpointSpectrum
