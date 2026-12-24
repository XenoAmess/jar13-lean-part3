module

public import FiniteTopologyR865EndpointOfMarkedProfile
public import FiniteTopologyLSWeakDeletionHighTargetAddEight

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum

/-- The old eight-point excess bound excludes every strict rise to an
ordinary category of at least six in the thirteen-point spectrum. -/
theorem not_realized_rise_high_target {a i b j : Nat} (rises : a < b) (high : 6 ≤ b) :
    ¬ ConnectedWeakTwoNonDiagonalProfileAt 13 a i b j := by
  rintro ⟨_, P, _, _, _, mark, size, connected, weak, before, after⟩
  have needed := connected_card_ge_targetOrdinary_add_eight_of_weakDeletion_rise
    weak connected (show 2 ≤ b by omega) before.1 after.1 rises
  omega

#print axioms not_realized_rise_high_target

end FiniteTopology.MarkedOrder.R865EndpointSpectrum
