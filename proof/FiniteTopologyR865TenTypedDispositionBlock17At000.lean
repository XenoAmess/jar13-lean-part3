module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenTypedMixedDispositionRosterPilot017
public import FiniteTopologyR865OriginalTenGeometricDonors1272
public import FiniteTopologyR865OriginalTenGeometricDonors0412
public import FiniteTopologyR865OriginalTenGeometricDonors1620
public import FiniteTopologyR865OriginalTenGeometricDonors1536
public import FiniteTopologyR865OriginalTenImmediateOrdTwo009
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors017_014
public import FiniteTopologyR865OriginalTenGeometricDonors1512
public import FiniteTopologyR865OriginalTenImmediateOrdTwo010
public import FiniteTopologyR865OriginalTenGeometricDonors1476
public import FiniteTopologyR865OriginalTenGeometricDonors1360
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors011_088
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors010_039
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors017_021
public import FiniteTopologyR865OriginalTenGeometricDonors1120
public import FiniteTopologyR865OriginalTenGeometricDonors0440
public import FiniteTopologyR865OriginalTenGeometricDonors1660
public import FiniteTopologyR865OriginalTenGeometricDonors0528
public import FiniteTopologyR865OriginalTenGeometricDonors1244
public import FiniteTopologyR865OriginalTenGeometricDonors1664
public import FiniteTopologyR865OriginalTenGeometricDonors0492
public import FiniteTopologyR865OriginalTenGeometricDonors0360

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_17_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock17.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock17.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock17.extract 8 16).toList = [[72, 1008, 1016, 0, 960, 960, 0, 0, 0, 0], [72, 1016, 1016, 0, 960, 960, 0, 0, 0, 0], [960, 80, 1008, 1008, 0, 960, 0, 0, 0, 0], [1008, 1016, 1016, 0, 960, 960, 0, 0, 0, 0], [1008, 1016, 984, 0, 960, 960, 0, 0, 0, 0], [1008, 984, 1000, 0, 960, 960, 0, 0, 0, 0], [1016, 1016, 1016, 0, 960, 960, 0, 0, 0, 0], [1016, 1016, 984, 0, 960, 960, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_008.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_009.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_010.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_011.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_012.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo009_excludes (r := [1008, 984, 1000, 0, 960, 960, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst017_014.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_015.first_cover order) after

theorem typed_original_dispositions_17_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock17.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock17.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock17.extract 16 24).toList = [[1016, 984, 1000, 0, 960, 960, 0, 0, 0, 0], [960, 1008, 1008, 1008, 0, 960, 0, 0, 0, 0], [456, 1008, 1016, 0, 960, 960, 0, 0, 0, 0], [456, 1016, 1016, 0, 960, 960, 0, 0, 0, 0], [464, 960, 1008, 1008, 0, 960, 0, 0, 0, 0], [912, 928, 1008, 1008, 0, 0, 896, 0, 0, 0], [912, 928, 1008, 976, 0, 0, 896, 0, 0, 0], [912, 928, 976, 992, 0, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo010_excludes (r := [1016, 984, 1000, 0, 960, 960, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_017.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_018.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst017_019.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst017_020.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst017_021.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_022.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_023.first_cover order) after

theorem typed_original_dispositions_17_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock17.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock17.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock17.extract 24 32).toList = [[1020, 1020, 480, 736, 864, 0, 0, 0, 0, 0], [864, 1016, 1016, 480, 736, 0, 0, 0, 0, 0], [464, 720, 1008, 1008, 0, 960, 0, 0, 0, 0], [456, 1008, 1016, 0, 960, 704, 0, 0, 0, 0], [456, 1016, 1016, 0, 960, 704, 0, 0, 0, 0], [464, 704, 1008, 1008, 0, 960, 0, 0, 0, 0], [912, 432, 1008, 1008, 0, 0, 896, 0, 0, 0], [912, 432, 1008, 976, 0, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_024.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_025.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_026.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_027.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_028.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_029.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst017_030.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_031.first_cover order) after

#print axioms typed_original_dispositions_17_008
#print axioms typed_original_dispositions_17_016
#print axioms typed_original_dispositions_17_024
end FiniteTopology.R865TenTargetReplay
