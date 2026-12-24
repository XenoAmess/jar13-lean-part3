module

public import FiniteTopologyOrientedWeakIncidenceCoverage
public import FiniteTopologyOrder13OrientedCoordinateData7
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part008
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part031
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part021
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part032
public import FiniteTopologyArchivedOrder13EmptyGeometries16
public import FiniteTopologyOrder13RankSevenHeavyCell0285Packed04Static
public import FiniteTopologyOrder13RankSevenHeavyCell0286Packed04Static
public import FiniteTopologyOrder13RankSevenHeavyCell0287Packed04Static
public import FiniteTopologyOrder13RankSevenHeavyCell0288Packed04Static
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part056
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part035
public import FiniteTopologyOrder13RankSevenHeavyCell0291Packed04Static
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part040
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part003
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part005
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part024
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part015
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part039
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part000
public import FiniteTopologyOrder13RankSevenHeavyCell0299Packed04Static
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part050
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part032
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part013
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part020
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part002
public import FiniteTopologyOrder13RankSevenHeavyCell0307Packed08LowerBundle10StaticCompact

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem archivedOrder13OrientedCoordinatePiece7_010_covered :
    ∀ cell ∈ archivedOrder13OrientedCoordinatePiece7_010, cell ≠ (6, [0, 0, 0, 0, 0, 0], 4) →
      OrientedWeakIncidenceCell 13 cell.1 cell.2.2 (13 - cell.1 - cell.2.2)
        Order13.certificates cell.2.1 := by
  intro cell member different
  simp only [archivedOrder13OrientedCoordinatePiece7_010, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order13RankSevenCell0280NoWeightedCandidate.result
  · exact Order13RankSevenCell0281NoWeightedCandidate.result
  · exact Order13RankSevenCell0282NoWeightedCandidate.result
  · exact Order13RankSevenCell0283NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries16_checked (7, [0, 0, 0, 1, 1, 1, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenHeavyCell0285Static.whole_geometry
  · exact Order13RankSevenHeavyCell0286Static.whole_geometry
  · exact Order13RankSevenHeavyCell0287Static.whole_geometry
  · exact Order13RankSevenHeavyCell0288Static.whole_geometry
  · exact Order13RankSevenCell0289NoWeightedCandidate.result
  · exact Order13RankSevenCell0290NoWeightedCandidate.result
  · exact Order13RankSevenHeavyCell0291Static.whole_geometry
  · exact Order13RankSevenCell0292NoWeightedCandidate.result
  · exact Order13RankSevenCell0293NoWeightedCandidate.result
  · exact Order13RankSevenCell0294NoWeightedCandidate.result
  · exact Order13RankSevenCell0295NoWeightedCandidate.result
  · exact Order13RankSevenCell0296NoWeightedCandidate.result
  · exact Order13RankSevenCell0297NoWeightedCandidate.result
  · exact Order13RankSevenCell0298NoWeightedCandidate.result
  · exact Order13RankSevenHeavyCell0299Static.whole_geometry
  · exact Order13RankSevenCell0300NoWeightedCandidate.result
  · exact Order13RankSevenCell0301NoWeightedCandidate.result
  · exact Order13RankSevenCell0302NoWeightedCandidate.result
  · exact Order13RankSevenCell0303NoWeightedCandidate.result
  · exact Order13RankSevenCell0304NoWeightedCandidate.result
  · exact Order13RankSevenCell0305NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries16_checked (7, [0, 0, 0, 1, 1, 2, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenHeavyCell0307LowerBundle10StaticCompact.whole_geometry

#print axioms archivedOrder13OrientedCoordinatePiece7_010_covered

end FiniteTopology
