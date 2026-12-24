module

public import FiniteTopologyOrientedWeakIncidenceCoverage
public import FiniteTopologyOrder13OrientedCoordinateData7
public import FiniteTopologyOrder13RankSevenHeavyCell0924Packed04Static
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part054
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part023
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part008
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part039
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part061
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part017
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part043
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part040
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part019
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part005
public import FiniteTopologyArchivedOrder13EmptyGeometries20
public import FiniteTopologyOrder13RankSevenCell0937ExactGeometryDirect
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part025
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part053
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part001
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part025
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part044
public import FiniteTopologyOrder13NoWeightedCandidateUpto00400Part068
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part062
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part040
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part038
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part027

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem archivedOrder13OrientedCoordinatePiece7_033_covered :
    ∀ cell ∈ archivedOrder13OrientedCoordinatePiece7_033, cell ≠ (6, [0, 0, 0, 0, 0, 0], 4) →
      OrientedWeakIncidenceCell 13 cell.1 cell.2.2 (13 - cell.1 - cell.2.2)
        Order13.certificates cell.2.1 := by
  intro cell member different
  simp only [archivedOrder13OrientedCoordinatePiece7_033, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order13RankSevenHeavyCell0924Static.whole_geometry
  · exact Order13RankSevenCell0925NoWeightedCandidate.result
  · exact Order13RankSevenCell0926NoWeightedCandidate.result
  · exact Order13RankSevenCell0927NoWeightedCandidate.result
  · exact Order13RankSevenCell0928NoWeightedCandidate.result
  · exact Order13RankSevenCell0929NoWeightedCandidate.result
  · exact Order13RankSevenCell0930NoWeightedCandidate.result
  · exact Order13RankSevenCell0931NoWeightedCandidate.result
  · exact Order13RankSevenCell0932NoWeightedCandidate.result
  · exact Order13RankSevenCell0933NoWeightedCandidate.result
  · exact Order13RankSevenCell0934NoWeightedCandidate.result
  · exact Order13RankSevenCell0935NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries20_checked (7, [0, 0, 1, 1, 1, 2, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0937ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0938NoWeightedCandidate.result
  · exact Order13RankSevenCell0939NoWeightedCandidate.result
  · exact Order13RankSevenCell0940NoWeightedCandidate.result
  · exact Order13RankSevenCell0941NoWeightedCandidate.result
  · exact Order13RankSevenCell0942NoWeightedCandidate.result
  · exact Order13RankSevenCell0943NoWeightedCandidate.result
  · exact Order13RankSevenCell0944NoWeightedCandidate.result
  · exact Order13RankSevenCell0945NoWeightedCandidate.result
  · exact Order13RankSevenCell0946NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries20_checked (7, [0, 0, 1, 1, 1, 3, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0948NoWeightedCandidate.result
  · exact Order13RankSevenCell0949NoWeightedCandidate.result
  · exact Order13RankSevenCell0950NoWeightedCandidate.result
  · exact Order13RankSevenCell0951NoWeightedCandidate.result

#print axioms archivedOrder13OrientedCoordinatePiece7_033_covered

end FiniteTopology
