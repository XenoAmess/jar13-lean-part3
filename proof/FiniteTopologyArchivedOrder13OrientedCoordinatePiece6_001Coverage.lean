module

public import FiniteTopologyOrientedWeakIncidenceCoverage
public import FiniteTopologyOrder13OrientedCoordinateData6
public import FiniteTopologyOrder13LowRanksCell0354ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto10000Part008
public import FiniteTopologyArchivedOrder13EmptyGeometries06
public import FiniteTopologyOrder13LowRanksCell0360ExactGeometryDirect
public import FiniteTopologyOrder13LowRanksHeavyCell0364Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13LowRanksHeavyCell0366Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13LowRanksHeavyCell0368Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13LowRanksHeavyCell0370Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13LowRanksHeavyCell0372Packed04StaticCompact
public import FiniteTopologyOrder13LowRanksHeavyCell0374Packed04StaticCompact
public import FiniteTopologyOrder13LowRanksHeavyCell0376Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto10000Part002
public import FiniteTopologyOrder13LowRanksHeavyCell0380Packed04StaticCompact
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto10000Part005
public import FiniteTopologyOrder13LowRanksHeavyCell0386Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13LowRanksHeavyCell0388Packed04StaticCompact
public import FiniteTopologyOrder13LowRanksHeavyCell0390Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13LowRanksHeavyCell0392Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13LowRanksHeavyCell0394Packed04StaticCompact
public import FiniteTopologyOrder13LowRanksHeavyCell0396Packed08LowerBundle10StaticCompact
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto10000Part010
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto05000Part010
public import FiniteTopologyOrder13LowRanksDirectNoWeightedCandidateUpto05000Part011
public import FiniteTopologyOrder13LowRanksCell0406UpperBlockCover
public import FiniteTopologyOrder13LowRanksHeavyCell0408Packed08LowerBundle10StaticCompact

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem archivedOrder13OrientedCoordinatePiece6_001_covered :
    ∀ cell ∈ archivedOrder13OrientedCoordinatePiece6_001, cell ≠ (6, [0, 0, 0, 0, 0, 0], 4) →
      OrientedWeakIncidenceCell 13 cell.1 cell.2.2 (13 - cell.1 - cell.2.2)
        Order13.certificates cell.2.1 := by
  intro cell member different
  simp only [archivedOrder13OrientedCoordinatePiece6_001, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order13LowRanksCell0354ExactGeometryDirect.whole_geometry
  · exact Order13LowRanksCell0356NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries06_checked (6, [0, 0, 0, 0, 7, 31], 4)
      (by decide +kernel))
  · exact Order13LowRanksCell0360ExactGeometryDirect.whole_geometry
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries06_checked (6, [0, 0, 0, 0, 15, 31], 4)
      (by decide +kernel))
  · exact Order13LowRanksHeavyCell0364LowerBundle10StaticCompact.whole_geometry
  · exact Order13LowRanksHeavyCell0366LowerBundle10StaticCompact.whole_geometry
  · exact Order13LowRanksHeavyCell0368LowerBundle10StaticCompact.whole_geometry
  · exact Order13LowRanksHeavyCell0370LowerBundle10StaticCompact.whole_geometry
  · exact Order13LowRanksHeavyCell0372StaticCompact.whole_geometry
  · exact Order13LowRanksHeavyCell0374StaticCompact.whole_geometry
  · exact Order13LowRanksHeavyCell0376LowerBundle10StaticCompact.whole_geometry
  · exact Order13LowRanksCell0378NoWeightedCandidate.result
  · exact Order13LowRanksHeavyCell0380StaticCompact.whole_geometry
  · exact Order13LowRanksCell0382NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries06_checked (6, [0, 0, 0, 1, 1, 31], 4)
      (by decide +kernel))
  · exact Order13LowRanksHeavyCell0386LowerBundle10StaticCompact.whole_geometry
  · exact Order13LowRanksHeavyCell0388StaticCompact.whole_geometry
  · exact Order13LowRanksHeavyCell0390LowerBundle10StaticCompact.whole_geometry
  · exact Order13LowRanksHeavyCell0392LowerBundle10StaticCompact.whole_geometry
  · exact Order13LowRanksHeavyCell0394StaticCompact.whole_geometry
  · exact Order13LowRanksHeavyCell0396LowerBundle10StaticCompact.whole_geometry
  · exact Order13LowRanksCell0398NoWeightedCandidate.result
  · exact Order13LowRanksCell0400NoWeightedCandidate.result
  · exact Order13LowRanksCell0402NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries06_checked (6, [0, 0, 0, 1, 2, 31], 4)
      (by decide +kernel))
  · exact Order13LowRanksCell0406.UpperBlockCover.whole_geometry
  · exact Order13LowRanksHeavyCell0408LowerBundle10StaticCompact.whole_geometry

#print axioms archivedOrder13OrientedCoordinatePiece6_001_covered

end FiniteTopology
