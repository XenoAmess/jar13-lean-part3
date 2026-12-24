module

public import FiniteTopologyOrientedWeakIncidenceCoverage
public import FiniteTopologyOrder13OrientedCoordinateData7
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part013
public import FiniteTopologyArchivedOrder13EmptyGeometries15
public import FiniteTopologyOrder13RankSevenCell0142ExactGeometryDirect
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part018
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part041
public import FiniteTopologyOrder13RankSevenCell0145ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0146ExactGeometryDirect
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part003
public import FiniteTopologyOrder13RankSevenHeavyCell0149Packed04Static
public import FiniteTopologyOrder13RankSevenHeavyCell0150Packed04Static
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part028
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part062
public import FiniteTopologyOrder13RankSevenHeavyCell0153Packed04Static
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part041
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part063
public import FiniteTopologyOrder13RankSevenCell0157ExactGeometryDirect
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part006
public import FiniteTopologyOrder13RankSevenCell0159ExactGeometryDirect
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part042
public import FiniteTopologyOrder13RankSevenCell0161ExactGeometryDirect
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part013
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part023
public import FiniteTopologyOrder13RankSevenCell0165ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0166ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0167ExactGeometryDirect

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem archivedOrder13OrientedCoordinatePiece7_005_covered :
    ∀ cell ∈ archivedOrder13OrientedCoordinatePiece7_005, cell ≠ (6, [0, 0, 0, 0, 0, 0], 4) →
      OrientedWeakIncidenceCell 13 cell.1 cell.2.2 (13 - cell.1 - cell.2.2)
        Order13.certificates cell.2.1 := by
  intro cell member different
  simp only [archivedOrder13OrientedCoordinatePiece7_005, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order13RankSevenCell0140NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries15_checked (7, [0, 0, 0, 0, 1, 14, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0142ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0143NoWeightedCandidate.result
  · exact Order13RankSevenCell0144NoWeightedCandidate.result
  · exact Order13RankSevenCell0145ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0146ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0147NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries15_checked (7, [0, 0, 0, 0, 1, 15, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenHeavyCell0149Static.whole_geometry
  · exact Order13RankSevenHeavyCell0150Static.whole_geometry
  · exact Order13RankSevenCell0151NoWeightedCandidate.result
  · exact Order13RankSevenCell0152NoWeightedCandidate.result
  · exact Order13RankSevenHeavyCell0153Static.whole_geometry
  · exact Order13RankSevenCell0154NoWeightedCandidate.result
  · exact Order13RankSevenCell0155NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries15_checked (7, [0, 0, 0, 0, 1, 17, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0157ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0158NoWeightedCandidate.result
  · exact Order13RankSevenCell0159ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0160NoWeightedCandidate.result
  · exact Order13RankSevenCell0161ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0162NoWeightedCandidate.result
  · exact Order13RankSevenCell0163NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries15_checked (7, [0, 0, 0, 0, 1, 19, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0165ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0166ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0167ExactGeometryDirect.whole_geometry

#print axioms archivedOrder13OrientedCoordinatePiece7_005_covered

end FiniteTopology
