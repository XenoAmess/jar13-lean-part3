module

public import FiniteTopologyR865DeepEightTightFloorTransport
public import FiniteTopologyDeepEightMarkedEndpointCatalogue

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenEightDeep

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem case48 :
    R490FloorChecks.branchFloorCheck 12 5
      (R490FloorChecks.vertexDeletionRows MarkedOrder.DeepEightTwoBeat.Candidate48.rows (12 : Fin 13)) = true := by
  have normalized : MarkedOrder.DeepEightTwoBeat.Candidate48.rows = [1020, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 60, 452, 3580] := rfl
  rw [normalized]
  exact old_floor_five_check_of_root_pair 0 1
    (by decide +kernel) (by decide) (by decide +kernel)

private theorem case49 :
    R490FloorChecks.branchFloorCheck 12 5
      (R490FloorChecks.vertexDeletionRows MarkedOrder.DeepEightTwoBeat.Candidate49.rows (12 : Fin 13)) = true := by
  have normalized : MarkedOrder.DeepEightTwoBeat.Candidate49.rows = [1020, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 60, 964, 4092] := rfl
  rw [normalized]
  exact old_floor_five_check_of_root_pair 0 1
    (by decide +kernel) (by decide) (by decide +kernel)

private theorem case50 :
    R490FloorChecks.branchFloorCheck 12 5
      (R490FloorChecks.vertexDeletionRows MarkedOrder.DeepEightTwoBeat.Candidate50.rows (12 : Fin 13)) = true := by
  have normalized : MarkedOrder.DeepEightTwoBeat.Candidate50.rows = [6136, 7160, 7288, 0, 0, 0, 0, 0, 0, 0, 4096, 4096, 0] := rfl
  rw [normalized]
  exact old_floor_five_check_of_root_pair 0 1
    (by decide +kernel) (by decide) (by decide +kernel)

private theorem case51 :
    R490FloorChecks.branchFloorCheck 12 5
      (R490FloorChecks.vertexDeletionRows MarkedOrder.DeepEightTwoBeat.Candidate51.rows (12 : Fin 13)) = true := by
  have normalized : MarkedOrder.DeepEightTwoBeat.Candidate51.rows = [6136, 7160, 7416, 0, 0, 0, 0, 0, 0, 0, 4096, 4096, 0] := rfl
  rw [normalized]
  exact old_floor_five_check_of_root_pair 0 1
    (by decide +kernel) (by decide) (by decide +kernel)

private theorem case52 :
    R490FloorChecks.branchFloorCheck 12 5
      (R490FloorChecks.vertexDeletionRows MarkedOrder.DeepEightTwoBeat.Candidate52.rows (12 : Fin 13)) = true := by
  have normalized : MarkedOrder.DeepEightTwoBeat.Candidate52.rows = [6136, 7160, 7672, 0, 0, 0, 0, 0, 0, 0, 4096, 4096, 0] := rfl
  rw [normalized]
  exact old_floor_five_check_of_root_pair 0 1
    (by decide +kernel) (by decide) (by decide +kernel)

private theorem case53 :
    R490FloorChecks.branchFloorCheck 12 5
      (R490FloorChecks.vertexDeletionRows MarkedOrder.DeepEightTwoBeat.Candidate53.rows (12 : Fin 13)) = true := by
  have normalized : MarkedOrder.DeepEightTwoBeat.Candidate53.rows = [6136, 7160, 8184, 0, 0, 0, 0, 0, 0, 0, 4096, 4096, 0] := rfl
  rw [normalized]
  exact old_floor_five_check_of_root_pair 0 2
    (by decide +kernel) (by decide) (by decide +kernel)

private theorem case54 :
    R490FloorChecks.branchFloorCheck 12 5
      (R490FloorChecks.vertexDeletionRows DeepEightPositive.Case54.rows (12 : Fin 13)) = true := by
  have normalized : DeepEightPositive.Case54.rows = [6136, 8184, 6264, 0, 0, 0, 0, 0, 0, 0, 4096, 4096, 0] := rfl
  rw [normalized]
  exact old_floor_five_check_of_root_pair 0 1
    (by decide +kernel) (by decide) (by decide +kernel)

private theorem case55 :
    R490FloorChecks.branchFloorCheck 12 5
      (R490FloorChecks.vertexDeletionRows MarkedOrder.DeepEightTwoBeat.Candidate55.rows (12 : Fin 13)) = true := by
  have normalized : MarkedOrder.DeepEightTwoBeat.Candidate55.rows = [6136, 8184, 6392, 0, 0, 0, 0, 0, 0, 0, 4096, 4096, 0] := rfl
  rw [normalized]
  exact old_floor_five_check_of_root_pair 0 1
    (by decide +kernel) (by decide) (by decide +kernel)

private theorem case56 :
    R490FloorChecks.branchFloorCheck 12 5
      (R490FloorChecks.vertexDeletionRows MarkedOrder.DeepEightTwoBeat.Candidate56.rows (12 : Fin 13)) = true := by
  have normalized : MarkedOrder.DeepEightTwoBeat.Candidate56.rows = [6136, 8184, 6648, 0, 0, 0, 0, 0, 0, 0, 4096, 4096, 0] := rfl
  rw [normalized]
  exact old_floor_five_check_of_root_pair 0 1
    (by decide +kernel) (by decide) (by decide +kernel)

theorem two_beat_case_48_through_57_floor_checks :
    R490FloorChecks.branchFloorCheck 12 5 (R490FloorChecks.vertexDeletionRows MarkedOrder.DeepEightTwoBeat.Candidate48.rows (12 : Fin 13)) = true ∧
    R490FloorChecks.branchFloorCheck 12 5 (R490FloorChecks.vertexDeletionRows MarkedOrder.DeepEightTwoBeat.Candidate49.rows (12 : Fin 13)) = true ∧
    R490FloorChecks.branchFloorCheck 12 5 (R490FloorChecks.vertexDeletionRows MarkedOrder.DeepEightTwoBeat.Candidate50.rows (12 : Fin 13)) = true ∧
    R490FloorChecks.branchFloorCheck 12 5 (R490FloorChecks.vertexDeletionRows MarkedOrder.DeepEightTwoBeat.Candidate51.rows (12 : Fin 13)) = true ∧
    R490FloorChecks.branchFloorCheck 12 5 (R490FloorChecks.vertexDeletionRows MarkedOrder.DeepEightTwoBeat.Candidate52.rows (12 : Fin 13)) = true ∧
    R490FloorChecks.branchFloorCheck 12 5 (R490FloorChecks.vertexDeletionRows MarkedOrder.DeepEightTwoBeat.Candidate53.rows (12 : Fin 13)) = true ∧
    R490FloorChecks.branchFloorCheck 12 5 (R490FloorChecks.vertexDeletionRows DeepEightPositive.Case54.rows (12 : Fin 13)) = true ∧
    R490FloorChecks.branchFloorCheck 12 5 (R490FloorChecks.vertexDeletionRows MarkedOrder.DeepEightTwoBeat.Candidate55.rows (12 : Fin 13)) = true ∧
    R490FloorChecks.branchFloorCheck 12 5 (R490FloorChecks.vertexDeletionRows MarkedOrder.DeepEightTwoBeat.Candidate56.rows (12 : Fin 13)) = true :=
  ⟨case48, case49, case50, case51, case52, case53, case54, case55, case56⟩

#print axioms two_beat_case_48_through_57_floor_checks

end FiniteTopology.WeakTwoThirteenEightDeep
