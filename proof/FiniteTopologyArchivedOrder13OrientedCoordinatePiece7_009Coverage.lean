module

public import FiniteTopologyOrientedWeakIncidenceCoverage
public import FiniteTopologyOrder13OrientedCoordinateData7
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part016
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part065
public import FiniteTopologyArchivedOrder13EmptyGeometries16
public import FiniteTopologyOrder13RankSevenCell0255ExactGeometryDirect
public import FiniteTopologyOrder13RankSevenCell0256ExactGeometry
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part054
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part061
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part056
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part061
public import FiniteTopologyOrder13RankSevenCell0264ExactGeometry
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto01500Part012
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part039
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto00800Part028
public import FiniteTopologyOrder13RankSevenHeavyCell0271Packed04Static
public import FiniteTopologyOrder13RankSevenHeavyCell0272Packed04Static
public import FiniteTopologyOrder13RankSevenHeavyCell0273Packed04Static
public import FiniteTopologyOrder13RankSevenHeavyCell0274Packed04Static
public import FiniteTopologyOrder13RankSevenHeavyCell0275Packed04StaticPinned
public import FiniteTopologyOrder13RankSevenHeavyCell0276Packed04Static
public import FiniteTopologyOrder13RankSevenHeavyCell0277Packed04Static
public import FiniteTopologyOrder13DirectNoWeightedCandidateUpto10000Part002
public import FiniteTopologyOrder13RankSevenHeavyCell0279Packed04Static

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem archivedOrder13OrientedCoordinatePiece7_009_covered :
    ∀ cell ∈ archivedOrder13OrientedCoordinatePiece7_009, cell ≠ (6, [0, 0, 0, 0, 0, 0], 4) →
      OrientedWeakIncidenceCell 13 cell.1 cell.2.2 (13 - cell.1 - cell.2.2)
        Order13.certificates cell.2.1 := by
  intro cell member different
  simp only [archivedOrder13OrientedCoordinatePiece7_009, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Order13RankSevenCell0252NoWeightedCandidate.result
  · exact Order13RankSevenCell0253NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries16_checked (7, [0, 0, 0, 0, 7, 11, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0255ExactGeometryDirect.whole_geometry
  · exact Order13RankSevenCell0256ExactGeometry.whole_geometry
  · exact Order13RankSevenCell0257NoWeightedCandidate.result
  · exact Order13RankSevenCell0258NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries16_checked (7, [0, 0, 0, 0, 7, 15, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0260NoWeightedCandidate.result
  · exact Order13RankSevenCell0261NoWeightedCandidate.result
  · exact Order13RankSevenCell0262NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries16_checked (7, [0, 0, 0, 0, 7, 23, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0264ExactGeometry.whole_geometry
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries16_checked (7, [0, 0, 0, 0, 7, 31, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0266NoWeightedCandidate.result
  · exact Order13RankSevenCell0267NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries16_checked (7, [0, 0, 0, 0, 15, 15, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenCell0269NoWeightedCandidate.result
  · exact Or.inl (List.all_eq_true.mp archivedOrder13EmptyGeometries16_checked (7, [0, 0, 0, 0, 15, 31, 63], 3)
      (by decide +kernel))
  · exact Order13RankSevenHeavyCell0271Static.whole_geometry
  · exact Order13RankSevenHeavyCell0272Static.whole_geometry
  · exact Order13RankSevenHeavyCell0273Static.whole_geometry
  · exact Order13RankSevenHeavyCell0274Static.whole_geometry
  · exact Order13RankSevenHeavyCell0275StaticPinned.whole_geometry
  · exact Order13RankSevenHeavyCell0276Static.whole_geometry
  · exact Order13RankSevenHeavyCell0277Static.whole_geometry
  · exact Order13RankSevenCell0278NoWeightedCandidate.result
  · exact Order13RankSevenHeavyCell0279Static.whole_geometry

#print axioms archivedOrder13OrientedCoordinatePiece7_009_covered

end FiniteTopology
