module

public import FiniteTopologyOrientedWeakIncidenceCoverage
public import FiniteTopologyOrder13OrientedCoordinateData7
public import FiniteTopologyArchivedOrder13EmptyGeometries16
public import FiniteTopologyOrder13RankSevenCell0337ExactGeometryDirect
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part014
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part024
public import FiniteTopologyOrder13RankSevenCell0340ExactGeometryDirect
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part056
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part005
public import FiniteTopologyOrder13RankSevenCell0343ExactGeometry
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part016
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part058
public import FiniteTopologyOrder13RankSevenHeavyCell0347Packed04Static
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part026
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part051
public import FiniteTopologyOrder13RankSevenHeavyCell0350Packed04Static
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part021
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part004
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part033
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part058
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part039
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part042
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part000
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part009
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part042
public import FiniteTopologyOrder13RankSevenCell0362ExactGeometryDirect
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part029

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem archivedOrder13OrientedCoordinatePiece7_012_covered :
    ∀ cell ∈ archivedOrder13OrientedCoordinatePiece7_012, cell ≠ (6, [0, 0, 0, 0, 0, 0], 4) →
      OrientedWeakIncidenceCell 13 cell.1 cell.2.2 (13 - cell.1 - cell.2.2)
        Order13.certificates cell.2.1 := by
  intro cell member different
  simp only [archivedOrder13OrientedCoordinatePiece7_012, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries16_checked (7, [0, 0, 0, 1, 1, 6, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0337ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0338NoWeightedCandidate.result
  · exact Order13RankSevenCell0339NoWeightedCandidate.result
  · exact Order13RankSevenCell0340ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0341NoWeightedCandidate.result
  · exact Order13RankSevenCell0342NoWeightedCandidate.result
  · exact Order13RankSevenCell0343ExactGeometry.whole_geometry
  · exact Order13RankSevenCell0344NoWeightedCandidate.result
  · exact Order13RankSevenCell0345NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries16_checked (7, [0, 0, 0, 1, 1, 7, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenHeavyCell0347Static.whole_geometry
  · exact Order13RankSevenCell0348NoWeightedCandidate.result
  · exact Order13RankSevenCell0349NoWeightedCandidate.result
  · exact Order13RankSevenHeavyCell0350Static.whole_geometry
  · exact Order13RankSevenCell0351NoWeightedCandidate.result
  · exact Order13RankSevenCell0352NoWeightedCandidate.result
  · exact Order13RankSevenCell0353NoWeightedCandidate.result
  · exact Order13RankSevenCell0354NoWeightedCandidate.result
  · exact Order13RankSevenCell0355NoWeightedCandidate.result
  · exact Order13RankSevenCell0356NoWeightedCandidate.result
  · exact Order13RankSevenCell0357NoWeightedCandidate.result
  · exact Order13RankSevenCell0358NoWeightedCandidate.result
  · exact Order13RankSevenCell0359NoWeightedCandidate.result
  · exact Order13RankSevenCell0360NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries16_checked (7, [0, 0, 0, 1, 1, 9, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0362ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0363NoWeightedCandidate.result

#print axioms archivedOrder13OrientedCoordinatePiece7_012_covered

end FiniteTopology
