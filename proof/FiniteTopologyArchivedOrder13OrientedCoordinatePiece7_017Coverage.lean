module

public import FiniteTopologyOrientedWeakIncidenceCoverage
public import FiniteTopologyOrder13OrientedCoordinateData7
public import FiniteTopologyOrder13RankSevenCell0476ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0477ExactGeometryDirect
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part001
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part058
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part063
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part032
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part006
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part033
public import FiniteTopologyArchivedOrder13EmptyGeometries17
public import FiniteTopologyOrder13RankSevenCell0485ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0486ExactGeometry
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part037
public import FiniteTopologyOrder13RankSevenCell0488ExactGeometry
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part014
public import FiniteTopologyOrder13RankSevenCell0491ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0492ExactGeometry
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part022
public import FiniteTopologyOrder13DirectRecoveryNoWeightedCandidateUpto00800Part002
public import FiniteTopologyOrder13RankSevenCell0497UpperBlockCover
public import FiniteTopologyOrder13RankSevenCell0498ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0499ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0500ExactGeometryDirect
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part038
public import FiniteTopologyOrder13RankSevenCell0502ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0503ExactGeometryDirect

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem archivedOrder13OrientedCoordinatePiece7_017_covered :
    ∀ cell ∈ archivedOrder13OrientedCoordinatePiece7_017, cell ≠ (6, [0, 0, 0, 0, 0, 0], 4) →
      OrientedWeakIncidenceCell 13 cell.1 cell.2.2 (13 - cell.1 - cell.2.2)
        Order13.certificates cell.2.1 := by
  intro cell member different
  simp only [archivedOrder13OrientedCoordinatePiece7_017, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order13RankSevenCell0476ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0477ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0478NoWeightedCandidate.result
  · exact Order13RankSevenCell0479NoWeightedCandidate.result
  · exact Order13RankSevenCell0480NoWeightedCandidate.result
  · exact Order13RankSevenCell0481NoWeightedCandidate.result
  · exact Order13RankSevenCell0482NoWeightedCandidate.result
  · exact Order13RankSevenCell0483NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries17_checked (7, [0, 0, 0, 1, 2, 13, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0485ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0486ExactGeometry.whole_geometry
  · exact Order13RankSevenCell0487NoWeightedCandidate.result
  · exact Order13RankSevenCell0488ExactGeometry.whole_geometry
  · exact Order13RankSevenCell0489NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries17_checked (7, [0, 0, 0, 1, 2, 15, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0491ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0492ExactGeometry.whole_geometry
  · exact Order13RankSevenCell0493NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries17_checked (7, [0, 0, 0, 1, 2, 27, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0495NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries17_checked (7, [0, 0, 0, 1, 2, 31, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0497.UpperBlockCover.whole_geometry
  · exact Order13RankSevenCell0498ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0499ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0500ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0501NoWeightedCandidate.result
  · exact Order13RankSevenCell0502ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0503ExactGeometryDirect.whole_geometry

#print axioms archivedOrder13OrientedCoordinatePiece7_017_covered

end FiniteTopology
