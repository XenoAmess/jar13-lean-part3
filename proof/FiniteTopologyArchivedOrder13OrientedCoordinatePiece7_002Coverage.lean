module

public import FiniteTopologyOrientedWeakIncidenceCoverage
public import FiniteTopologyOrder13OrientedCoordinateData7
public import FiniteTopologyOrder13RankSevenHeavyCell0056Packed04Static
public import FiniteTopologyOrder13RankSevenHeavyCell0057Packed04Static
public import FiniteTopologyOrder13RankSevenHeavyCell0058Packed04StaticCompact
public import FiniteTopologyOrder13RankSevenHeavyCell0059Packed04StaticCompact
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part043
public import FiniteTopologyOrder13RankSevenHeavyCell0061Packed04Static
public import FiniteTopologyOrder13RankSevenHeavyCell0062Packed04StaticCompact
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part045
public import FiniteTopologyArchivedOrder13EmptyGeometries15
public import FiniteTopologyOrder13RankSevenHeavyCell0065Packed04StaticCompact
public import FiniteTopologyOrder13RankSevenHeavyCell0066Packed04Static
public import FiniteTopologyOrder13RankSevenHeavyCell0067Packed04StaticCompact
public import FiniteTopologyOrder13RankSevenHeavyCell0068Packed04StaticCompact
public import FiniteTopologyOrder13RankSevenHeavyCell0069Packed04StaticCompact
public import FiniteTopologyOrder13RankSevenHeavyCell0070Packed04StaticCompact
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part045
public import FiniteTopologyOrder13RankSevenHeavyCell0072Packed04Static
public import FiniteTopologyOrder13RankSevenHeavyCell0073Packed04StaticCompact
public import FiniteTopologyOrder13RankSevenHeavyCell0074Packed04StaticCompact
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part057
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part022
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part024
public import FiniteTopologyOrder13RankSevenHeavyCell0078Packed04StaticCompact
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto05000Part026
public import FiniteTopologyOrder13RankSevenCell0081UpperBlockCover
public import FiniteTopologyOrder13RankSevenHeavyCell0082Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13RankSevenHeavyCell0083Packed08LowerBundle10StaticCompact

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem archivedOrder13OrientedCoordinatePiece7_002_covered :
    ∀ cell ∈ archivedOrder13OrientedCoordinatePiece7_002, cell ≠ (6, [0, 0, 0, 0, 0, 0], 4) →
      OrientedWeakIncidenceCell 13 cell.1 cell.2.2 (13 - cell.1 - cell.2.2)
        Order13.certificates cell.2.1 := by
  intro cell member different
  simp only [archivedOrder13OrientedCoordinatePiece7_002, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order13RankSevenHeavyCell0056Static.whole_geometry
  · exact Order13RankSevenHeavyCell0057Static.whole_geometry
  · exact Order13RankSevenHeavyCell0058StaticCompact.whole_geometry
  · exact Order13RankSevenHeavyCell0059StaticCompact.whole_geometry
  · exact Order13RankSevenCell0060NoWeightedCandidate.result
  · exact Order13RankSevenHeavyCell0061Static.whole_geometry
  · exact Order13RankSevenHeavyCell0062StaticCompact.whole_geometry
  · exact Order13RankSevenCell0063NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries15_checked (7, [0, 0, 0, 0, 1, 1, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenHeavyCell0065StaticCompact.whole_geometry
  · exact Order13RankSevenHeavyCell0066Static.whole_geometry
  · exact Order13RankSevenHeavyCell0067StaticCompact.whole_geometry
  · exact Order13RankSevenHeavyCell0068StaticCompact.whole_geometry
  · exact Order13RankSevenHeavyCell0069StaticCompact.whole_geometry
  · exact Order13RankSevenHeavyCell0070StaticCompact.whole_geometry
  · exact Order13RankSevenCell0071NoWeightedCandidate.result
  · exact Order13RankSevenHeavyCell0072Static.whole_geometry
  · exact Order13RankSevenHeavyCell0073StaticCompact.whole_geometry
  · exact Order13RankSevenHeavyCell0074StaticCompact.whole_geometry
  · exact Order13RankSevenCell0075NoWeightedCandidate.result
  · exact Order13RankSevenCell0076NoWeightedCandidate.result
  · exact Order13RankSevenCell0077NoWeightedCandidate.result
  · exact Order13RankSevenHeavyCell0078StaticCompact.whole_geometry
  · exact Order13RankSevenCell0079NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries15_checked (7, [0, 0, 0, 0, 1, 2, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0081.UpperBlockCover.whole_geometry
  · exact Order13RankSevenHeavyCell0082LowerBundle10StaticCompact.whole_geometry
  · exact Order13RankSevenHeavyCell0083LowerBundle10StaticCompact.whole_geometry

#print axioms archivedOrder13OrientedCoordinatePiece7_002_covered

end FiniteTopology
