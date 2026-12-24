module

public import FiniteTopologyOrientedWeakIncidenceCoverage
public import FiniteTopologyOrder13OrientedCoordinateData7
public import FiniteTopologyOrder13ArchivedOrientedGeometry
public import FiniteTopologyOrder13HeavyWeightedEmpty001
public import FiniteTopologyOrder13HeavyWeightedEmpty002
public import FiniteTopologyOrder13RankSevenHeavyCell0003Packed04CachedLowerThinFinalPinned
public import FiniteTopologyOrder13RankSevenHeavyCell0004Packed04CachedLowerThinFinalPinned
public import FiniteTopologyOrder13RankSevenCell0005UpperBlockCover
public import FiniteTopologyArchivedOrder13EmptyGeometries15
public import FiniteTopologyOrder13RankSevenHeavyCell0007Packed04Static
public import FiniteTopologyOrder13RankSevenHeavyCell0008Packed04StaticCompact
public import FiniteTopologyOrder13RankSevenHeavyCell0009Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13RankSevenHeavyCell0010Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13RankSevenHeavyCell0011Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13RankSevenHeavyCell0012Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13RankSevenHeavyCell0013Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13RankSevenHeavyCell0014Packed04Static
public import FiniteTopologyOrder13RankSevenHeavyCell0015Packed04Static
public import FiniteTopologyOrder13RankSevenHeavyCell0016Packed04Static
public import FiniteTopologyOrder13RankSevenHeavyCell0017Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13RankSevenHeavyCell0018Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13RankSevenHeavyCell0019Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13RankSevenCell0021UpperBlockCover
public import FiniteTopologyOrder13RankSevenHeavyCell0022Packed04CachedLowerThinFinalPinned
public import FiniteTopologyOrder13RankSevenCell0023UpperBlockCover
public import FiniteTopologyOrder13RankSevenHeavyCell0024Packed04CachedLowerThinFinalPinned
public import FiniteTopologyOrder13RankSevenHeavyCell0025Packed04CachedLowerThinFinalPinned
public import FiniteTopologyOrder13RankSevenHeavyCell0026Packed04CachedLowerThinFinalPinned
public import FiniteTopologyOrder13RankSevenHeavyCell0027Packed04

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem archivedOrder13OrientedCoordinatePiece7_000_covered :
    ∀ cell ∈ archivedOrder13OrientedCoordinatePiece7_000, cell ≠ (6, [0, 0, 0, 0, 0, 0], 4) →
      OrientedWeakIncidenceCell 13 cell.1 cell.2.2 (13 - cell.1 - cell.2.2)
        Order13.certificates cell.2.1 := by
  intro cell member different
  simp only [archivedOrder13OrientedCoordinatePiece7_000, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact archivedRankSevenAntichainImpossible
  · exact Order13HeavyWeightedEmpty001.result
  · exact Order13HeavyWeightedEmpty002.result
  · exact Order13RankSevenHeavyCell0003CachedLowerThinFinalPinned.whole_geometry
  · exact Order13RankSevenHeavyCell0004CachedLowerThinFinalPinned.whole_geometry
  · exact Order13RankSevenCell0005.UpperBlockCover.whole_geometry
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries15_checked (7, [0, 0, 0, 0, 0, 0, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenHeavyCell0007Static.whole_geometry
  · exact Order13RankSevenHeavyCell0008StaticCompact.whole_geometry
  · exact Order13RankSevenHeavyCell0009LowerBundle10StaticCompact.whole_geometry
  · exact Order13RankSevenHeavyCell0010LowerBundle10StaticCompact.whole_geometry
  · exact Order13RankSevenHeavyCell0011LowerBundle10StaticCompact.whole_geometry
  · exact Order13RankSevenHeavyCell0012LowerBundle10StaticCompact.whole_geometry
  · exact Order13RankSevenHeavyCell0013LowerBundle10StaticCompact.whole_geometry
  · exact Order13RankSevenHeavyCell0014Static.whole_geometry
  · exact Order13RankSevenHeavyCell0015Static.whole_geometry
  · exact Order13RankSevenHeavyCell0016Static.whole_geometry
  · exact Order13RankSevenHeavyCell0017LowerBundle10StaticCompact.whole_geometry
  · exact Order13RankSevenHeavyCell0018LowerBundle10StaticCompact.whole_geometry
  · exact Order13RankSevenHeavyCell0019LowerBundle10StaticCompact.whole_geometry
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries15_checked (7, [0, 0, 0, 0, 0, 1, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0021.UpperBlockCover.whole_geometry
  · exact Order13RankSevenHeavyCell0022CachedLowerThinFinalPinned.whole_geometry
  · exact Order13RankSevenCell0023.UpperBlockCover.whole_geometry
  · exact Order13RankSevenHeavyCell0024CachedLowerThinFinalPinned.whole_geometry
  · exact Order13RankSevenHeavyCell0025CachedLowerThinFinalPinned.whole_geometry
  · exact Order13RankSevenHeavyCell0026CachedLowerThinFinalPinned.whole_geometry
  · exact Order13RankSevenHeavyCell0027.whole_geometry

#print axioms archivedOrder13OrientedCoordinatePiece7_000_covered

end FiniteTopology
