module

public import FiniteTopologyOrientedWeakIncidenceCoverage
public import FiniteTopologyOrder13OrientedCoordinateData6
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part054
public import FiniteTopologyArchivedOrder13EmptyGeometries06
public import FiniteTopologyOrder13LowRanksCell0470ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksCell0472ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksCell0474ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part047
public import FiniteTopologyOrder13LowRanksCell0480ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksCell0484UpperBlockCover
public import FiniteTopologyOrder13LowRanksCell0486ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksCell0488ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksCell0490ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksCell0492ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksCell0494ExactGeometryDirect
public import FiniteTopologyArchivedOrder13EmptyGeometries07
public import FiniteTopologyOrder13LowRanksCell0498ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksCell0500ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part045
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part036
public import FiniteTopologyOrder13LowRanksCell0508ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksCell0510ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksCell0512ExactGeometry
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part033
public import FiniteTopologyOrder13LowRanksCell0518ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part035

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem archivedOrder13OrientedCoordinatePiece6_003_covered :
    ∀ cell ∈ archivedOrder13OrientedCoordinatePiece6_003, cell ≠ (6, [0, 0, 0, 0, 0, 0], 4) →
      OrientedWeakIncidenceCell 13 cell.1 cell.2.2 (13 - cell.1 - cell.2.2)
        Order13.certificates cell.2.1 := by
  intro cell member different
  simp only [archivedOrder13OrientedCoordinatePiece6_003, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order13LowRanksCell0466NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries06_checked (6, [0, 0, 0, 1, 9, 31], 4)
      (by decide +kernel))
  · exact Order13LowRanksCell0470ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0472ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0474ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0476NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries06_checked (6, [0, 0, 0, 1, 11, 31], 4)
      (by decide +kernel))
  · exact Order13LowRanksCell0480ExactGeometryDirect.whole_geometry
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries06_checked (6, [0, 0, 0, 1, 15, 31], 4)
      (by decide +kernel))
  · exact Order13LowRanksCell0484.UpperBlockCover.whole_geometry
  · exact Order13LowRanksCell0486ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0488ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0490ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0492ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0494ExactGeometryDirect.whole_geometry
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries07_checked (6, [0, 0, 0, 3, 3, 31], 4)
      (by decide +kernel))
  · exact Order13LowRanksCell0498ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0500ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0502NoWeightedCandidate.result
  · exact Order13LowRanksCell0504NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries07_checked (6, [0, 0, 0, 3, 5, 31], 4)
      (by decide +kernel))
  · exact Order13LowRanksCell0508ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0510ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0512ExactGeometry.whole_geometry
  · exact Order13LowRanksCell0514NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries07_checked (6, [0, 0, 0, 3, 7, 31], 4)
      (by decide +kernel))
  · exact Order13LowRanksCell0518ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0520NoWeightedCandidate.result

#print axioms archivedOrder13OrientedCoordinatePiece6_003_covered

end FiniteTopology
