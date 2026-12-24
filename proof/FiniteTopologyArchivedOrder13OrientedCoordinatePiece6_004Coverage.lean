module

public import FiniteTopologyOrientedWeakIncidenceCoverage
public import FiniteTopologyOrder13OrientedCoordinateData6
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part035
public import FiniteTopologyArchivedOrder13EmptyGeometries07
public import FiniteTopologyOrder13LowRanksCell0526ExactGeometry
public import FiniteTopologyOrder13LowRanksCell0530ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part023
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part019
public import FiniteTopologyOrder13LowRanksHeavyCell0540
public import FiniteTopologyOrder13LowRanksHeavyCell0542Packed04
public import FiniteTopologyOrder13LowRanksHeavyCell0544Packed04Static
public import FiniteTopologyOrder13LowRanksHeavyCell0546Packed04Static
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto05000Part007
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto05000Part009
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part046
public import FiniteTopologyOrder13LowRanksHeavyCell0558
public import FiniteTopologyOrder13LowRanksCell0560ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto10000Part003
public import FiniteTopologyOrder13LowRanksCell0564ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part048
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part041
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto10000Part000
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part056

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem archivedOrder13OrientedCoordinatePiece6_004_covered :
    ∀ cell ∈ archivedOrder13OrientedCoordinatePiece6_004, cell ≠ (6, [0, 0, 0, 0, 0, 0], 4) →
      OrientedWeakIncidenceCell 13 cell.1 cell.2.2 (13 - cell.1 - cell.2.2)
        Order13.certificates cell.2.1 := by
  intro cell member different
  simp only [archivedOrder13OrientedCoordinatePiece6_004, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order13LowRanksCell0522NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries07_checked (6, [0, 0, 0, 3, 11, 31], 4)
      (by decide +kernel))
  · exact Order13LowRanksCell0526ExactGeometry.whole_geometry
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries07_checked (6, [0, 0, 0, 3, 15, 31], 4)
      (by decide +kernel))
  · exact Order13LowRanksCell0530ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0532NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries07_checked (6, [0, 0, 0, 7, 7, 31], 4)
      (by decide +kernel))
  · exact Order13LowRanksCell0536NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries07_checked (6, [0, 0, 0, 7, 15, 31], 4)
      (by decide +kernel))
  · exact Order13LowRanksHeavyCell0540.whole_geometry
  · exact Order13LowRanksHeavyCell0542.whole_geometry
  · exact Order13LowRanksHeavyCell0544Static.whole_geometry
  · exact Order13LowRanksHeavyCell0546Static.whole_geometry
  · exact Order13LowRanksCell0548NoWeightedCandidate.result
  · exact Order13LowRanksCell0550NoWeightedCandidate.result
  · exact Order13LowRanksCell0552NoWeightedCandidate.result
  · exact Order13LowRanksCell0554NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries07_checked (6, [0, 0, 1, 1, 1, 31], 4)
      (by decide +kernel))
  · exact Order13LowRanksHeavyCell0558.whole_geometry
  · exact Order13LowRanksCell0560ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0562NoWeightedCandidate.result
  · exact Order13LowRanksCell0564ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0566NoWeightedCandidate.result
  · exact Order13LowRanksCell0568NoWeightedCandidate.result
  · exact Order13LowRanksCell0570NoWeightedCandidate.result
  · exact Order13LowRanksCell0572NoWeightedCandidate.result
  · exact Order13LowRanksCell0574NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries07_checked (6, [0, 0, 1, 1, 2, 31], 4)
      (by decide +kernel))

#print axioms archivedOrder13OrientedCoordinatePiece6_004_covered

end FiniteTopology
