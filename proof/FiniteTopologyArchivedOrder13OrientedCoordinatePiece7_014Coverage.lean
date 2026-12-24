module

public import FiniteTopologyOrientedWeakIncidenceCoverage
public import FiniteTopologyOrder13OrientedCoordinateData7
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part045
public import FiniteTopologyArchivedOrder13EmptyGeometries16
public import FiniteTopologyOrder13RankSevenCell0394ExactGeometry
public import FiniteTopologyOrder13RankSevenHeavyCell0396Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part052
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part012
public import FiniteTopologyOrder13RankSevenCell0399ExactGeometryDirect
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part031
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part042
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part044
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part025
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part033
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part007
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part007
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part029
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part043
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part008
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part014
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part005
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part036
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part022
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part057
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part021
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part049
public import FiniteTopologyOrder13RankSevenCell0419ExactGeometryDirect

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem archivedOrder13OrientedCoordinatePiece7_014_covered :
    ∀ cell ∈ archivedOrder13OrientedCoordinatePiece7_014, cell ≠ (6, [0, 0, 0, 0, 0, 0], 4) →
      OrientedWeakIncidenceCell 13 cell.1 cell.2.2 (13 - cell.1 - cell.2.2)
        Order13.certificates cell.2.1 := by
  intro cell member different
  simp only [archivedOrder13OrientedCoordinatePiece7_014, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order13RankSevenCell0392NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries16_checked (7, [0, 0, 0, 1, 1, 27, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0394ExactGeometry.whole_geometry
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries16_checked (7, [0, 0, 0, 1, 1, 31, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenHeavyCell0396LowerBundle10StaticCompact.whole_geometry
  · exact Order13RankSevenCell0397NoWeightedCandidate.result
  · exact Order13RankSevenCell0398NoWeightedCandidate.result
  · exact Order13RankSevenCell0399ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0400NoWeightedCandidate.result
  · exact Order13RankSevenCell0401NoWeightedCandidate.result
  · exact Order13RankSevenCell0402NoWeightedCandidate.result
  · exact Order13RankSevenCell0403NoWeightedCandidate.result
  · exact Order13RankSevenCell0404NoWeightedCandidate.result
  · exact Order13RankSevenCell0405NoWeightedCandidate.result
  · exact Order13RankSevenCell0406NoWeightedCandidate.result
  · exact Order13RankSevenCell0407NoWeightedCandidate.result
  · exact Order13RankSevenCell0408NoWeightedCandidate.result
  · exact Order13RankSevenCell0409NoWeightedCandidate.result
  · exact Order13RankSevenCell0410NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries16_checked (7, [0, 0, 0, 1, 2, 3, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0412NoWeightedCandidate.result
  · exact Order13RankSevenCell0413NoWeightedCandidate.result
  · exact Order13RankSevenCell0414NoWeightedCandidate.result
  · exact Order13RankSevenCell0415NoWeightedCandidate.result
  · exact Order13RankSevenCell0416NoWeightedCandidate.result
  · exact Order13RankSevenCell0417NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries16_checked (7, [0, 0, 0, 1, 2, 4, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0419ExactGeometryDirect.whole_geometry

#print axioms archivedOrder13OrientedCoordinatePiece7_014_covered

end FiniteTopology
