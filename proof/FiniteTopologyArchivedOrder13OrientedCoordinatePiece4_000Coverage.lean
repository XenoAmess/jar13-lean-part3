module

public import FiniteTopologyOrientedWeakIncidenceCoverage
public import FiniteTopologyOrder13OrientedCoordinateData4
public import FiniteTopologyOrder13LowRanksCell0046LocalOrbitWholeGeometry
public import FiniteTopologyOrder13LowRanksHeavyCell0047Packed04CachedLowerUnfiltered
public import FiniteTopologyOrder13LowRanksHeavyCell0050Packed04CachedLowerPinned
public import FiniteTopologyOrder13LowRanksCell0051ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksCell0054ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part040
public import FiniteTopologyArchivedOrder13EmptyGeometries01
public import FiniteTopologyOrder13LowRanksCell0062ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part038
public import FiniteTopologyOrder13LowRanksCell0066ExactGeometry
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part025
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part009
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part008
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto03000Part010
public import FiniteTopologyOrder13LowRanksCell0082ExactGeometry
public import FiniteTopologyOrder13LowRanksCell0083ExactGeometry
public import FiniteTopologyArchivedOrder13EmptyGeometries02

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem archivedOrder13OrientedCoordinatePiece4_000_covered :
    ∀ cell ∈ archivedOrder13OrientedCoordinatePiece4_000, cell ≠ (6, [0, 0, 0, 0, 0, 0], 4) →
      OrientedWeakIncidenceCell 13 cell.1 cell.2.2 (13 - cell.1 - cell.2.2)
        Order13.certificates cell.2.1 := by
  intro cell member different
  simp only [archivedOrder13OrientedCoordinatePiece4_000, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order13LowRanksCell0046.whole_geometry
  · exact Order13LowRanksHeavyCell0047CachedLowerUnfiltered.whole_geometry
  · exact Order13LowRanksHeavyCell0050CachedLowerPinned.whole_geometry
  · exact Order13LowRanksCell0051ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0054ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0055NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries01_checked (4, [0, 0, 0, 7], 5)
      (by decide +kernel))
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries01_checked (4, [0, 0, 0, 7], 6)
      (by decide +kernel))
  · exact Order13LowRanksCell0062ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0063NoWeightedCandidate.result
  · exact Order13LowRanksCell0066ExactGeometry.whole_geometry
  · exact Order13LowRanksCell0067NoWeightedCandidate.result
  · exact Order13LowRanksCell0070NoWeightedCandidate.result
  · exact Order13LowRanksCell0071NoWeightedCandidate.result
  · exact Order13LowRanksCell0074NoWeightedCandidate.result
  · exact Order13LowRanksCell0075NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries01_checked (4, [0, 0, 1, 7], 5)
      (by decide +kernel))
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries01_checked (4, [0, 0, 1, 7], 6)
      (by decide +kernel))
  · exact Order13LowRanksCell0082ExactGeometry.whole_geometry
  · exact Order13LowRanksCell0083ExactGeometry.whole_geometry
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries01_checked (4, [0, 0, 3, 7], 5)
      (by decide +kernel))
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries01_checked (4, [0, 0, 3, 7], 6)
      (by decide +kernel))
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries01_checked (4, [0, 1, 1, 1], 5)
      (by decide +kernel))
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries01_checked (4, [0, 1, 1, 1], 6)
      (by decide +kernel))
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries01_checked (4, [0, 1, 1, 3], 5)
      (by decide +kernel))
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries01_checked (4, [0, 1, 1, 3], 6)
      (by decide +kernel))
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries02_checked (4, [0, 1, 1, 7], 5)
      (by decide +kernel))
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries02_checked (4, [0, 1, 1, 7], 6)
      (by decide +kernel))

#print axioms archivedOrder13OrientedCoordinatePiece4_000_covered

end FiniteTopology
