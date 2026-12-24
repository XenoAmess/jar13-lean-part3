module

public import FiniteTopologyOrientedWeakIncidenceCoverage
public import FiniteTopologyOrder13OrientedCoordinateData7
public import FiniteTopologyArchivedOrder13EmptyGeometries18
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part003
public import FiniteTopologyOrder13NoWeightedCandidateUpto00400Part020
public import FiniteTopologyOrder13RankSevenCell0705ExactGeometry
public import FiniteTopologyOrder13RankSevenHeavyCell0707Packed04Static
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part035
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part017
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part014
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part026
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part073
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part047
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part077
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part049
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part056
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part011
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part010
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part034
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part040
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part004
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part046
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part009
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part042

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem archivedOrder13OrientedCoordinatePiece7_025_covered :
    ∀ cell ∈ archivedOrder13OrientedCoordinatePiece7_025, cell ≠ (6, [0, 0, 0, 0, 0, 0], 4) →
      OrientedWeakIncidenceCell 13 cell.1 cell.2.2 (13 - cell.1 - cell.2.2)
        Order13.certificates cell.2.1 := by
  intro cell member different
  simp only [archivedOrder13OrientedCoordinatePiece7_025, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries18_checked (7, [0, 0, 0, 1, 7, 15, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0701NoWeightedCandidate.result
  · exact Order13RankSevenCell0702NoWeightedCandidate.result
  · exact Order13RankSevenCell0703NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries18_checked (7, [0, 0, 0, 1, 7, 23, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0705ExactGeometry.whole_geometry
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries18_checked (7, [0, 0, 0, 1, 7, 31, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenHeavyCell0707Static.whole_geometry
  · exact Order13RankSevenCell0708NoWeightedCandidate.result
  · exact Order13RankSevenCell0709NoWeightedCandidate.result
  · exact Order13RankSevenCell0710NoWeightedCandidate.result
  · exact Order13RankSevenCell0711NoWeightedCandidate.result
  · exact Order13RankSevenCell0712NoWeightedCandidate.result
  · exact Order13RankSevenCell0713NoWeightedCandidate.result
  · exact Order13RankSevenCell0714NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries18_checked (7, [0, 0, 0, 1, 9, 9, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0716NoWeightedCandidate.result
  · exact Order13RankSevenCell0717NoWeightedCandidate.result
  · exact Order13RankSevenCell0718NoWeightedCandidate.result
  · exact Order13RankSevenCell0719NoWeightedCandidate.result
  · exact Order13RankSevenCell0720NoWeightedCandidate.result
  · exact Order13RankSevenCell0721NoWeightedCandidate.result
  · exact Order13RankSevenCell0722NoWeightedCandidate.result
  · exact Order13RankSevenCell0723NoWeightedCandidate.result
  · exact Order13RankSevenCell0724NoWeightedCandidate.result
  · exact Order13RankSevenCell0725NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries18_checked (7, [0, 0, 0, 1, 9, 11, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0727NoWeightedCandidate.result

#print axioms archivedOrder13OrientedCoordinatePiece7_025_covered

end FiniteTopology
