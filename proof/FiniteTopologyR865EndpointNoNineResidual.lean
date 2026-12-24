module

public import FiniteTopologyR865EndpointSourceCoordinates
import all FiniteTopologyModernSharpDropProof

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum

open Topology

theorem not_realized_deep_nine_source {b j : Nat} :
    ¬ ConnectedWeakTwoNonDiagonalProfileAt 13 9 2 b j := by
  intro actual
  have shallow := (source_nine_shallow_of_realized_high_source (by decide) actual).2
  omega

/-- The established two-block normal form confines strict ordinary drops from
nine to the shallow targets of ordinary category five through eight. -/
theorem target_of_strict_drop_from_nine {i b j : Nat}
    (drop : b < 9) (actual : ConnectedWeakTwoNonDiagonalProfileAt 13 9 i b j) :
    5 ≤ b ∧ j = 1 := by
  have coordinates := ordinary_and_zero_depth_coordinates actual
  obtain ⟨_, P, _, _, _, point, size, connected, weak, before, after⟩ := actual
  have paths := (orderComponentCount_eq_one_iff_connected point).mp connected
  let sizes := sharpTwoBlockSizes 9 b
  obtain ⟨label, marked⟩ := strict_weakDeletion_add_four_marked_orderIso_canonical
    weak point paths (by decide) drop before.1 after.1 (by omega)
  let deletion := marked_deletion_equiv label marked
  have low : 5 ≤ b := by
    by_contra! small
    have bound (i : Fin 2) : sizes i ≤ sizes 1 := by
      fin_cases i
      · change b - 1 ≤ 9 - b
        omega
      · rfl
    have modelCategory := WeakTwoIncidenceBlock.target_ordinary sizes (1 : Fin 2) rfl bound
    have equal := after.1.unique (modelCategory.of_homeomorph (lowerSetHomeomorph deletion.symm))
    change b = (9 - b) + 1 at equal
    omega
  have cover := (WeakTwoIncidenceBlock.target_first_cover sizes).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr deletion 1)).symm
  have shallow := (leastStableSubdivisionDepth_le_iff after.2.2.1 1).mpr
    ⟨cover, after.2.2.1.2 1⟩
  have nonzero : j ≠ 0 := by
    intro zero
    have equal := coordinates.2.2.2.mp zero
    omega
  exact ⟨low, by rw [after.2.2.2] at shallow; omega⟩

#print axioms not_realized_deep_nine_source
#print axioms target_of_strict_drop_from_nine

end FiniteTopology.MarkedOrder.R865EndpointSpectrum
