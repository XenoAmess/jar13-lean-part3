module

public import FiniteTopologyOrientedWeakIncidenceCoverage
public import FiniteTopologyOrder13OrientedCoordinateData7
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part008
public import FiniteTopologyArchivedOrder13EmptyGeometries15
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part063
public import FiniteTopologyOrder13RankSevenCell0172UpperBlockCover
public import FiniteTopologyOrder13RankSevenCell0173ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0174ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0175ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0176ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0177ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0178ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0179ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0180ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0181ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0182ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0184ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0185ExactGeometryDirect
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part004
public import FiniteTopologyOrder13RankSevenCell0187ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0188ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0189ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0190ExactGeometryDirect
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part028
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part064
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part016
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part051
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part052

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem archivedOrder13OrientedCoordinatePiece7_006_covered :
    ∀ cell ∈ archivedOrder13OrientedCoordinatePiece7_006, cell ≠ (6, [0, 0, 0, 0, 0, 0], 4) →
      OrientedWeakIncidenceCell 13 cell.1 cell.2.2 (13 - cell.1 - cell.2.2)
        Order13.certificates cell.2.1 := by
  intro cell member different
  simp only [archivedOrder13OrientedCoordinatePiece7_006, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order13RankSevenCell0168NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries15_checked (7, [0, 0, 0, 0, 1, 23, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0170NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries15_checked (7, [0, 0, 0, 0, 1, 31, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0172.UpperBlockCover.whole_geometry
  · exact Order13RankSevenCell0173ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0174ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0175ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0176ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0177ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0178ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0179ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0180ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0181ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0182ExactGeometryDirect.whole_geometry
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries15_checked (7, [0, 0, 0, 0, 3, 3, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0184ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0185ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0186NoWeightedCandidate.result
  · exact Order13RankSevenCell0187ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0188ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0189ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0190ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0191NoWeightedCandidate.result
  · exact Order13RankSevenCell0192NoWeightedCandidate.result
  · exact Order13RankSevenCell0193NoWeightedCandidate.result
  · exact Order13RankSevenCell0194NoWeightedCandidate.result
  · exact Order13RankSevenCell0195NoWeightedCandidate.result

#print axioms archivedOrder13OrientedCoordinatePiece7_006_covered

end FiniteTopology
