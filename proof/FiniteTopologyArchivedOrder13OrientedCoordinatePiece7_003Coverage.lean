module

public import FiniteTopologyOrientedWeakIncidenceCoverage
public import FiniteTopologyOrder13OrientedCoordinateData7
public import FiniteTopologyOrder13RankSevenHeavyCell0084Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part055
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part034
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part019
public import FiniteTopologyOrder13RankSevenCell0088ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenHeavyCell0089Packed04Static
public import FiniteTopologyOrder13RankSevenHeavyCell0090Packed04StaticCompact
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part039
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part015
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part007
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part052
public import FiniteTopologyOrder13RankSevenHeavyCell0095Packed04Static
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part025
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part032
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part056
public import FiniteTopologyArchivedOrder13EmptyGeometries15
public import FiniteTopologyOrder13RankSevenHeavyCell0101
public import FiniteTopologyOrder13RankSevenCell0102ExactGeometryDirect
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part051
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part011
public import FiniteTopologyOrder13RankSevenCell0105ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0106ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenHeavyCell0107Packed04Static
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part030
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part037
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part030
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part061

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem archivedOrder13OrientedCoordinatePiece7_003_covered :
    ∀ cell ∈ archivedOrder13OrientedCoordinatePiece7_003, cell ≠ (6, [0, 0, 0, 0, 0, 0], 4) →
      OrientedWeakIncidenceCell 13 cell.1 cell.2.2 (13 - cell.1 - cell.2.2)
        Order13.certificates cell.2.1 := by
  intro cell member different
  simp only [archivedOrder13OrientedCoordinatePiece7_003, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order13RankSevenHeavyCell0084LowerBundle10StaticCompact.whole_geometry
  · exact Order13RankSevenCell0085NoWeightedCandidate.result
  · exact Order13RankSevenCell0086NoWeightedCandidate.result
  · exact Order13RankSevenCell0087NoWeightedCandidate.result
  · exact Order13RankSevenCell0088ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenHeavyCell0089Static.whole_geometry
  · exact Order13RankSevenHeavyCell0090StaticCompact.whole_geometry
  · exact Order13RankSevenCell0091NoWeightedCandidate.result
  · exact Order13RankSevenCell0092NoWeightedCandidate.result
  · exact Order13RankSevenCell0093NoWeightedCandidate.result
  · exact Order13RankSevenCell0094NoWeightedCandidate.result
  · exact Order13RankSevenHeavyCell0095Static.whole_geometry
  · exact Order13RankSevenCell0096NoWeightedCandidate.result
  · exact Order13RankSevenCell0097NoWeightedCandidate.result
  · exact Order13RankSevenCell0098NoWeightedCandidate.result
  · exact Order13RankSevenCell0099NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries15_checked (7, [0, 0, 0, 0, 1, 3, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenHeavyCell0101.whole_geometry
  · exact Order13RankSevenCell0102ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0103NoWeightedCandidate.result
  · exact Order13RankSevenCell0104NoWeightedCandidate.result
  · exact Order13RankSevenCell0105ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0106ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenHeavyCell0107Static.whole_geometry
  · exact Order13RankSevenCell0108NoWeightedCandidate.result
  · exact Order13RankSevenCell0109NoWeightedCandidate.result
  · exact Order13RankSevenCell0110NoWeightedCandidate.result
  · exact Order13RankSevenCell0111NoWeightedCandidate.result

#print axioms archivedOrder13OrientedCoordinatePiece7_003_covered

end FiniteTopology
