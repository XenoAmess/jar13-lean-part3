module

public import FiniteTopologyOrientedWeakIncidenceCoverage
public import FiniteTopologyOrder13OrientedCoordinateData5
public import FiniteTopologyOrder13LowRanksCell0151ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksCell0152ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksCell0154ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksCell0155ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksCell0157ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part042
public import FiniteTopologyArchivedOrder13EmptyGeometries02
public import FiniteTopologyOrder13LowRanksCell0163ExactGeometry
public import FiniteTopologyOrder13LowRanksCell0164ExactGeometry
public import FiniteTopologyOrder13LowRanksHeavyCell0169Packed04Static
public import FiniteTopologyOrder13LowRanksHeavyCell0170Packed04Static
public import FiniteTopologyOrder13LowRanksHeavyCell0172Packed04Static
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto10000Part001
public import FiniteTopologyOrder13LowRanksCell0175ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part052
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto05000Part006
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part053
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part034
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part028
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part029
public import FiniteTopologyArchivedOrder13EmptyGeometries03
public import FiniteTopologyOrder13LowRanksCell0190ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksCell0191ExactGeometryDirect

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem archivedOrder13OrientedCoordinatePiece5_001_covered :
    ∀ cell ∈ archivedOrder13OrientedCoordinatePiece5_001, cell ≠ (6, [0, 0, 0, 0, 0, 0], 4) →
      OrientedWeakIncidenceCell 13 cell.1 cell.2.2 (13 - cell.1 - cell.2.2)
        Order13.certificates cell.2.1 := by
  intro cell member different
  simp only [archivedOrder13OrientedCoordinatePiece5_001, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order13LowRanksCell0151ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0152ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0154ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0155ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0157ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0158NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries02_checked (5, [0, 0, 0, 3, 15], 4)
      (by decide +kernel))
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries02_checked (5, [0, 0, 0, 3, 15], 5)
      (by decide +kernel))
  · exact Order13LowRanksCell0163ExactGeometry.whole_geometry
  · exact Order13LowRanksCell0164ExactGeometry.whole_geometry
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries02_checked (5, [0, 0, 0, 7, 15], 4)
      (by decide +kernel))
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries02_checked (5, [0, 0, 0, 7, 15], 5)
      (by decide +kernel))
  · exact Order13LowRanksHeavyCell0169Static.whole_geometry
  · exact Order13LowRanksHeavyCell0170Static.whole_geometry
  · exact Order13LowRanksHeavyCell0172Static.whole_geometry
  · exact Order13LowRanksCell0173NoWeightedCandidate.result
  · exact Order13LowRanksCell0175ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0176NoWeightedCandidate.result
  · exact Order13LowRanksCell0178NoWeightedCandidate.result
  · exact Order13LowRanksCell0179NoWeightedCandidate.result
  · exact Order13LowRanksCell0181NoWeightedCandidate.result
  · exact Order13LowRanksCell0182NoWeightedCandidate.result
  · exact Order13LowRanksCell0184NoWeightedCandidate.result
  · exact Order13LowRanksCell0185NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries03_checked (5, [0, 0, 1, 1, 15], 4)
      (by decide +kernel))
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries03_checked (5, [0, 0, 1, 1, 15], 5)
      (by decide +kernel))
  · exact Order13LowRanksCell0190ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0191ExactGeometryDirect.whole_geometry

#print axioms archivedOrder13OrientedCoordinatePiece5_001_covered

end FiniteTopology
