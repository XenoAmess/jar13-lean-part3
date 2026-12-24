module

public import FiniteTopologyOrientedWeakIncidenceCoverage
public import FiniteTopologyOrder13OrientedCoordinateData7
public import FiniteTopologyArchivedOrder13EmptyGeometries19
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part013
public import FiniteTopologyOrder13NoWeightedCandidateUpto00400Part049
public import FiniteTopologyOrder13NoWeightedCandidateUpto00120Part044
public import FiniteTopologyOrder13RankSevenCell0901ExactGeometry
public import FiniteTopologyOrder13NoWeightedCandidateUpto00120Part041
public import FiniteTopologyOrder13RankSevenCell0903ExactGeometry
public import FiniteTopologyOrder13NoWeightedCandidateUpto00120Part026
public import FiniteTopologyOrder13RankSevenCell0906ExactGeometry
public import FiniteTopologyOrder13NoWeightedCandidateUpto00400Part008
public import FiniteTopologyOrder13NoWeightedCandidateUpto00120Part017
public import FiniteTopologyArchivedOrder13EmptyGeometries20
public import FiniteTopologyOrder13NoWeightedCandidateUpto00120Part012
public import FiniteTopologyOrder13RankSevenHeavyCell0913
public import FiniteTopologyOrder13RankSevenHeavyCell0914Packed04Static
public import FiniteTopologyOrder13RankSevenHeavyCell0915Packed04Static
public import FiniteTopologyOrder13RankSevenHeavyCell0916Packed04Static
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part044
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part046
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part031
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto03000Part032
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part080
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part081

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem archivedOrder13OrientedCoordinatePiece7_032_covered :
    ∀ cell ∈ archivedOrder13OrientedCoordinatePiece7_032, cell ≠ (6, [0, 0, 0, 0, 0, 0], 4) →
      OrientedWeakIncidenceCell 13 cell.1 cell.2.2 (13 - cell.1 - cell.2.2)
        Order13.certificates cell.2.1 := by
  intro cell member different
  simp only [archivedOrder13OrientedCoordinatePiece7_032, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries19_checked (7, [0, 0, 0, 3, 15, 31, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0897NoWeightedCandidate.result
  · exact Order13RankSevenCell0898NoWeightedCandidate.result
  · exact Order13RankSevenCell0899NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries19_checked (7, [0, 0, 0, 7, 7, 7, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0901ExactGeometry.whole_geometry
  · exact Order13RankSevenCell0902NoWeightedCandidate.result
  · exact Order13RankSevenCell0903ExactGeometry.whole_geometry
  · exact Order13RankSevenCell0904NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries19_checked (7, [0, 0, 0, 7, 7, 15, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0906ExactGeometry.whole_geometry
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries19_checked (7, [0, 0, 0, 7, 7, 31, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0908NoWeightedCandidate.result
  · exact Order13RankSevenCell0909NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries20_checked (7, [0, 0, 0, 7, 15, 15, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0911NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries20_checked (7, [0, 0, 0, 7, 15, 31, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenHeavyCell0913.whole_geometry
  · exact Order13RankSevenHeavyCell0914Static.whole_geometry
  · exact Order13RankSevenHeavyCell0915Static.whole_geometry
  · exact Order13RankSevenHeavyCell0916Static.whole_geometry
  · exact Order13RankSevenCell0917NoWeightedCandidate.result
  · exact Order13RankSevenCell0918NoWeightedCandidate.result
  · exact Order13RankSevenCell0919NoWeightedCandidate.result
  · exact Order13RankSevenCell0920NoWeightedCandidate.result
  · exact Order13RankSevenCell0921NoWeightedCandidate.result
  · exact Order13RankSevenCell0922NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries20_checked (7, [0, 0, 1, 1, 1, 1, 63], 3)
      (by decide +kernel))

#print axioms archivedOrder13OrientedCoordinatePiece7_032_covered

end FiniteTopology
