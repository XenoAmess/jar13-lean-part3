module

public import FiniteTopologyOrientedWeakIncidenceCoverage
public import FiniteTopologyOrder13OrientedCoordinateData6
public import FiniteTopologyOrder13LowRanksCell0410ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksCell0412ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksHeavyCell0414Packed04StaticCompact
public import FiniteTopologyOrder13LowRanksCell0416ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto05000Part003
public import FiniteTopologyOrder13LowRanksCell0420ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto10000Part009
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part051
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part052
public import FiniteTopologyArchivedOrder13EmptyGeometries06
public import FiniteTopologyOrder13LowRanksCell0430ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksCell0432ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto10000Part004
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part054
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part049
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto05000Part002
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part050
public import FiniteTopologyOrder13LowRanksCell0446ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto05000Part004
public import FiniteTopologyOrder13LowRanksCell0450ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksCell0452ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part044
public import FiniteTopologyOrder13LowRanksHeavyCell0458Packed04Static
public import FiniteTopologyOrder13LowRanksCell0460ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part053
public import FiniteTopologyOrder13LowRanksHeavyCell0464Packed04Static

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem archivedOrder13OrientedCoordinatePiece6_002_covered :
    ∀ cell ∈ archivedOrder13OrientedCoordinatePiece6_002, cell ≠ (6, [0, 0, 0, 0, 0, 0], 4) →
      OrientedWeakIncidenceCell 13 cell.1 cell.2.2 (13 - cell.1 - cell.2.2)
        Order13.certificates cell.2.1 := by
  intro cell member different
  simp only [archivedOrder13OrientedCoordinatePiece6_002, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order13LowRanksCell0410ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0412ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksHeavyCell0414StaticCompact.whole_geometry
  · exact Order13LowRanksCell0416ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0418NoWeightedCandidate.result
  · exact Order13LowRanksCell0420ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0422NoWeightedCandidate.result
  · exact Order13LowRanksCell0424NoWeightedCandidate.result
  · exact Order13LowRanksCell0426NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries06_checked (6, [0, 0, 0, 1, 3, 31], 4)
      (by decide +kernel))
  · exact Order13LowRanksCell0430ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0432ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0434NoWeightedCandidate.result
  · exact Order13LowRanksCell0436NoWeightedCandidate.result
  · exact Order13LowRanksCell0438NoWeightedCandidate.result
  · exact Order13LowRanksCell0440NoWeightedCandidate.result
  · exact Order13LowRanksCell0442NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries06_checked (6, [0, 0, 0, 1, 6, 31], 4)
      (by decide +kernel))
  · exact Order13LowRanksCell0446ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0448NoWeightedCandidate.result
  · exact Order13LowRanksCell0450ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0452ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0454NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries06_checked (6, [0, 0, 0, 1, 7, 31], 4)
      (by decide +kernel))
  · exact Order13LowRanksHeavyCell0458Static.whole_geometry
  · exact Order13LowRanksCell0460ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0462NoWeightedCandidate.result
  · exact Order13LowRanksHeavyCell0464Static.whole_geometry

#print axioms archivedOrder13OrientedCoordinatePiece6_002_covered

end FiniteTopology
