module

public import FiniteTopologyOrientedWeakIncidenceCoverage
public import FiniteTopologyOrder13OrientedCoordinateData7
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part053
public import FiniteTopologyOrder13RankSevenCell0029ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenHeavyCell0030Packed04Static
public import FiniteTopologyOrder13RankSevenHeavyCell0031Packed04CachedLowerThinFinalPinned
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part037
public import FiniteTopologyArchivedOrder13EmptyGeometries15
public import FiniteTopologyOrder13RankSevenCell0034UpperBlockCover
public import FiniteTopologyOrder13RankSevenHeavyCell0035Packed04
public import FiniteTopologyOrder13RankSevenHeavyCell0036Packed04
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part043
public import FiniteTopologyOrder13RankSevenCell0038ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0039ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenHeavyCell0040Packed04Static
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part017
public import FiniteTopologyOrder13RankSevenCell0043ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0044ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0045ExactGeometryDirect
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part000
public import FiniteTopologyOrder13RankSevenCell0048ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenHeavyCell0050Packed04Static
public import FiniteTopologyOrder13RankSevenHeavyCell0051Packed04StaticCompact
public import FiniteTopologyOrder13RankSevenHeavyCell0052Packed04StaticCompact
public import FiniteTopologyOrder13RankSevenHeavyCell0053Packed04StaticCompact
public import FiniteTopologyOrder13RankSevenHeavyCell0054Packed04StaticCompact
public import FiniteTopologyOrder13RankSevenHeavyCell0055Packed04Static

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem archivedOrder13OrientedCoordinatePiece7_001_covered :
    ∀ cell ∈ archivedOrder13OrientedCoordinatePiece7_001, cell ≠ (6, [0, 0, 0, 0, 0, 0], 4) →
      OrientedWeakIncidenceCell 13 cell.1 cell.2.2 (13 - cell.1 - cell.2.2)
        Order13.certificates cell.2.1 := by
  intro cell member different
  simp only [archivedOrder13OrientedCoordinatePiece7_001, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order13RankSevenCell0028NoWeightedCandidate.result
  · exact Order13RankSevenCell0029ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenHeavyCell0030Static.whole_geometry
  · exact Order13RankSevenHeavyCell0031CachedLowerThinFinalPinned.whole_geometry
  · exact Order13RankSevenCell0032NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries15_checked (7, [0, 0, 0, 0, 0, 3, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0034.UpperBlockCover.whole_geometry
  · exact Order13RankSevenHeavyCell0035.whole_geometry
  · exact Order13RankSevenHeavyCell0036.whole_geometry
  · exact Order13RankSevenCell0037NoWeightedCandidate.result
  · exact Order13RankSevenCell0038ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0039ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenHeavyCell0040Static.whole_geometry
  · exact Order13RankSevenCell0041NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries15_checked (7, [0, 0, 0, 0, 0, 7, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0043ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0044ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0045ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0046NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries15_checked (7, [0, 0, 0, 0, 0, 15, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0048ExactGeometryDirect.whole_geometry
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries15_checked (7, [0, 0, 0, 0, 0, 31, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenHeavyCell0050Static.whole_geometry
  · exact Order13RankSevenHeavyCell0051StaticCompact.whole_geometry
  · exact Order13RankSevenHeavyCell0052StaticCompact.whole_geometry
  · exact Order13RankSevenHeavyCell0053StaticCompact.whole_geometry
  · exact Order13RankSevenHeavyCell0054StaticCompact.whole_geometry
  · exact Order13RankSevenHeavyCell0055Static.whole_geometry

#print axioms archivedOrder13OrientedCoordinatePiece7_001_covered

end FiniteTopology
