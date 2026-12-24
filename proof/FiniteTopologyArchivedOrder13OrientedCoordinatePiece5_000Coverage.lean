module

public import FiniteTopologyOrientedWeakIncidenceCoverage
public import FiniteTopologyOrder13OrientedCoordinateData5
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbitWholeGeometry
public import FiniteTopologyOrder13LowRanksCell0110UpperBlockCover
public import FiniteTopologyOrder13LowRanksCell0112UpperBlockCover
public import FiniteTopologyOrder13LowRanksCell0113UpperBlockCover
public import FiniteTopologyOrder13LowRanksCell0115UpperBlockCover
public import FiniteTopologyOrder13LowRanksHeavyCell0116Packed04CachedLowerThinFinalPinned
public import FiniteTopologyOrder13LowRanksHeavyCell0118Packed04
public import FiniteTopologyOrder13LowRanksHeavyCell0119Packed04CachedLowerThinFinalPinned
public import FiniteTopologyArchivedOrder13EmptyGeometries02
public import FiniteTopologyOrder13LowRanksCell0124UpperBlockCover
public import FiniteTopologyOrder13LowRanksHeavyCell0125Packed04CachedLowerThinFinalStaticPinned
public import FiniteTopologyOrder13LowRanksCell0127UpperBlockCover
public import FiniteTopologyOrder13LowRanksHeavyCell0128Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13LowRanksCell0130UpperBlockCover
public import FiniteTopologyOrder13LowRanksHeavyCell0131Packed04CachedLowerThinFinalPinned
public import FiniteTopologyOrder13LowRanksHeavyCell0133Packed04Static
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto10000Part007
public import FiniteTopologyOrder13LowRanksCell0136ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksCell0137ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksHeavyCell0139Packed04Static
public import FiniteTopologyOrder13LowRanksHeavyCell0140Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto05000Part005
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto05000Part001
public import FiniteTopologyOrder13LowRanksCell0148ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksCell0149ExactGeometryDirect

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem archivedOrder13OrientedCoordinatePiece5_000_covered :
    ∀ cell ∈ archivedOrder13OrientedCoordinatePiece5_000, cell ≠ (6, [0, 0, 0, 0, 0, 0], 4) →
      OrientedWeakIncidenceCell 13 cell.1 cell.2.2 (13 - cell.1 - cell.2.2)
        Order13.certificates cell.2.1 := by
  intro cell member different
  simp only [archivedOrder13OrientedCoordinatePiece5_000, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order13LowRanksCell0109.whole_geometry
  · exact Order13LowRanksCell0110.UpperBlockCover.whole_geometry
  · exact Order13LowRanksCell0112.UpperBlockCover.whole_geometry
  · exact Order13LowRanksCell0113.UpperBlockCover.whole_geometry
  · exact Order13LowRanksCell0115.UpperBlockCover.whole_geometry
  · exact Order13LowRanksHeavyCell0116CachedLowerThinFinalPinned.whole_geometry
  · exact Order13LowRanksHeavyCell0118.whole_geometry
  · exact Order13LowRanksHeavyCell0119CachedLowerThinFinalPinned.whole_geometry
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries02_checked (5, [0, 0, 0, 0, 15], 4)
      (by decide +kernel))
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries02_checked (5, [0, 0, 0, 0, 15], 5)
      (by decide +kernel))
  · exact Order13LowRanksCell0124.UpperBlockCover.whole_geometry
  · exact Order13LowRanksHeavyCell0125CachedLowerThinFinalStaticPinned.whole_geometry
  · exact Order13LowRanksCell0127.UpperBlockCover.whole_geometry
  · exact Order13LowRanksHeavyCell0128LowerBundle10StaticCompact.whole_geometry
  · exact Order13LowRanksCell0130.UpperBlockCover.whole_geometry
  · exact Order13LowRanksHeavyCell0131CachedLowerThinFinalPinned.whole_geometry
  · exact Order13LowRanksHeavyCell0133Static.whole_geometry
  · exact Order13LowRanksCell0134NoWeightedCandidate.result
  · exact Order13LowRanksCell0136ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0137ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksHeavyCell0139Static.whole_geometry
  · exact Order13LowRanksHeavyCell0140LowerBundle10StaticCompact.whole_geometry
  · exact Order13LowRanksCell0142NoWeightedCandidate.result
  · exact Order13LowRanksCell0143NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries02_checked (5, [0, 0, 0, 1, 15], 4)
      (by decide +kernel))
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries02_checked (5, [0, 0, 0, 1, 15], 5)
      (by decide +kernel))
  · exact Order13LowRanksCell0148ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0149ExactGeometryDirect.whole_geometry

#print axioms archivedOrder13OrientedCoordinatePiece5_000_covered

end FiniteTopology
