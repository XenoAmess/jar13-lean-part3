module

public import FiniteTopologyOrientedWeakIncidenceCoverage
public import FiniteTopologyOrder13OrientedCoordinateData6
public import FiniteTopologyOrder13LowRanksHeavyCell0300Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13LowRanksHeavyCell0302Packed04CachedLowerThinFinalPinned
public import FiniteTopologyOrder13LowRanksHeavyCell0304Packed04CachedLowerThinFinalPinned
public import FiniteTopologyOrder13LowRanksHeavyCell0306Packed04CachedLowerThinFinalPinned
public import FiniteTopologyArchivedOrder13EmptyGeometries05
public import FiniteTopologyOrder13LowRanksHeavyCell0310Packed04CachedLowerThinFinalStaticPinned
public import FiniteTopologyOrder13LowRanksHeavyCell0312Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13LowRanksHeavyCell0314Packed04CachedLowerThinFinalStaticPinned
public import FiniteTopologyOrder13LowRanksHeavyCell0316Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13LowRanksHeavyCell0318Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13LowRanksHeavyCell0320Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13LowRanksHeavyCell0322Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13LowRanksHeavyCell0324Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13LowRanksHeavyCell0326Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13LowRanksHeavyCell0328Packed08LowerBundle10StaticCompact
public import FiniteTopologyArchivedOrder13EmptyGeometries06
public import FiniteTopologyOrder13LowRanksCell0332UpperBlockCover
public import FiniteTopologyOrder13LowRanksHeavyCell0334Packed04CachedLowerThinFinalPinned
public import FiniteTopologyOrder13LowRanksCell0336UpperBlockCover
public import FiniteTopologyOrder13LowRanksHeavyCell0338Packed04CachedLowerPinned
public import FiniteTopologyOrder13LowRanksHeavyCell0340Packed04CachedLowerThinFinalPinned
public import FiniteTopologyOrder13LowRanksHeavyCell0342Packed04CachedLowerThinFinalPinned
public import FiniteTopologyOrder13LowRanksHeavyCell0344Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13LowRanksHeavyCell0346Packed04CachedLowerThinFinalPinned
public import FiniteTopologyOrder13LowRanksCell0350UpperBlockCover
public import FiniteTopologyOrder13LowRanksCell0352ExactGeometryDirect

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem archivedOrder13OrientedCoordinatePiece6_000_covered :
    ∀ cell ∈ archivedOrder13OrientedCoordinatePiece6_000, cell ≠ (6, [0, 0, 0, 0, 0, 0], 4) →
      OrientedWeakIncidenceCell 13 cell.1 cell.2.2 (13 - cell.1 - cell.2.2)
        Order13.certificates cell.2.1 := by
  intro cell member different
  simp only [archivedOrder13OrientedCoordinatePiece6_000, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (different rfl).elim
  · exact Order13LowRanksHeavyCell0300LowerBundle10StaticCompact.whole_geometry
  · exact Order13LowRanksHeavyCell0302CachedLowerThinFinalPinned.whole_geometry
  · exact Order13LowRanksHeavyCell0304CachedLowerThinFinalPinned.whole_geometry
  · exact Order13LowRanksHeavyCell0306CachedLowerThinFinalPinned.whole_geometry
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries05_checked (6, [0, 0, 0, 0, 0, 31], 4)
      (by decide +kernel))
  · exact Order13LowRanksHeavyCell0310CachedLowerThinFinalStaticPinned.whole_geometry
  · exact Order13LowRanksHeavyCell0312LowerBundle10StaticCompact.whole_geometry
  · exact Order13LowRanksHeavyCell0314CachedLowerThinFinalStaticPinned.whole_geometry
  · exact Order13LowRanksHeavyCell0316LowerBundle10StaticCompact.whole_geometry
  · exact Order13LowRanksHeavyCell0318LowerBundle10StaticCompact.whole_geometry
  · exact Order13LowRanksHeavyCell0320LowerBundle10StaticCompact.whole_geometry
  · exact Order13LowRanksHeavyCell0322LowerBundle10StaticCompact.whole_geometry
  · exact Order13LowRanksHeavyCell0324LowerBundle10StaticCompact.whole_geometry
  · exact Order13LowRanksHeavyCell0326LowerBundle10StaticCompact.whole_geometry
  · exact Order13LowRanksHeavyCell0328LowerBundle10StaticCompact.whole_geometry
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries06_checked (6, [0, 0, 0, 0, 1, 31], 4)
      (by decide +kernel))
  · exact Order13LowRanksCell0332.UpperBlockCover.whole_geometry
  · exact Order13LowRanksHeavyCell0334CachedLowerThinFinalPinned.whole_geometry
  · exact Order13LowRanksCell0336.UpperBlockCover.whole_geometry
  · exact Order13LowRanksHeavyCell0338CachedLowerPinned.whole_geometry
  · exact Order13LowRanksHeavyCell0340CachedLowerThinFinalPinned.whole_geometry
  · exact Order13LowRanksHeavyCell0342CachedLowerThinFinalPinned.whole_geometry
  · exact Order13LowRanksHeavyCell0344LowerBundle10StaticCompact.whole_geometry
  · exact Order13LowRanksHeavyCell0346CachedLowerThinFinalPinned.whole_geometry
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries06_checked (6, [0, 0, 0, 0, 3, 31], 4)
      (by decide +kernel))
  · exact Order13LowRanksCell0350.UpperBlockCover.whole_geometry
  · exact Order13LowRanksCell0352ExactGeometryDirect.whole_geometry

#print axioms archivedOrder13OrientedCoordinatePiece6_000_covered

end FiniteTopology
