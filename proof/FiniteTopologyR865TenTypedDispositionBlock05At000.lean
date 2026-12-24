module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors1388
public import FiniteTopologyR865OriginalTenGeometricDonors1168
public import FiniteTopologyR865OriginalTenImmediateOrdTwo002
public import FiniteTopologyR865OriginalTenGeometricDonors1432
public import FiniteTopologyR865OriginalTenGeometricDonors1304
public import FiniteTopologyR865OriginalTenGeometricDonors1060
public import FiniteTopologyR865OriginalTenGeometricDonors0736
public import FiniteTopologyR865OriginalTenGeometricDonors0664
public import FiniteTopologyR865OriginalTenGeometricDonors1452
public import FiniteTopologyR865OriginalTenGeometricDonors1656
public import FiniteTopologyR865OriginalTenGeometricDonors1508
public import FiniteTopologyR865OriginalTenGeometricDonors1372
public import FiniteTopologyR865OriginalTenGeometricDonors1752
public import FiniteTopologyR865OriginalTenGeometricDonors1740
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors032_031
public import FiniteTopologyR865OriginalTenGeometricDonors1728
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors005_023
public import FiniteTopologyR865OriginalTenGeometricDonors1528
public import FiniteTopologyR865OriginalTenGeometricDonors1392
public import FiniteTopologyR865OriginalTenGeometricDonors1736
public import FiniteTopologyR865OriginalTenGeometricDonors1572
public import FiniteTopologyR865OriginalTenGeometricDonors1704

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_05_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock05.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock05.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock05.extract 0 8).toList = [[144, 992, 1008, 1008, 0, 896, 896, 0, 0, 0], [144, 992, 1008, 944, 0, 896, 896, 0, 0, 0], [144, 992, 944, 976, 0, 896, 896, 0, 0, 0], [144, 1008, 1008, 1008, 0, 896, 896, 0, 0, 0], [144, 1008, 1008, 944, 0, 896, 896, 0, 0, 0], [984, 1000, 1008, 448, 448, 576, 0, 0, 0, 0], [144, 1008, 944, 976, 0, 896, 896, 0, 0, 0], [448, 1008, 1008, 976, 448, 576, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_000.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_001.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo002_excludes (r := [144, 992, 944, 976, 0, 896, 896, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_003.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_004.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo002_excludes (r := [984, 1000, 1008, 448, 448, 576, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo002_excludes (r := [144, 1008, 944, 976, 0, 896, 896, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_007.first_cover order) after

theorem typed_original_dispositions_05_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock05.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock05.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock05.extract 8 16).toList = [[448, 1008, 976, 992, 448, 576, 0, 0, 0, 0], [448, 1008, 976, 736, 448, 576, 0, 0, 0, 0], [896, 160, 992, 992, 992, 0, 896, 0, 0, 0], [992, 992, 1008, 1008, 0, 896, 896, 0, 0, 0], [992, 992, 1008, 944, 0, 896, 896, 0, 0, 0], [992, 992, 944, 944, 0, 896, 896, 0, 0, 0], [992, 992, 944, 976, 0, 896, 896, 0, 0, 0], [1020, 1020, 0, 992, 992, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_008.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_009.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_010.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_011.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_012.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_013.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_014.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_015.first_cover order) after

theorem typed_original_dispositions_05_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock05.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock05.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock05.extract 16 24).toList = [[992, 1016, 1016, 0, 992, 896, 896, 0, 0, 0], [992, 1008, 1008, 1008, 0, 896, 896, 0, 0, 0], [992, 1008, 1008, 944, 0, 896, 896, 0, 0, 0], [992, 1008, 944, 944, 0, 896, 896, 0, 0, 0], [992, 1008, 944, 976, 0, 896, 896, 0, 0, 0], [1000, 1016, 1016, 0, 992, 896, 896, 0, 0, 0], [992, 944, 976, 944, 0, 896, 896, 0, 0, 0], [1008, 1008, 1008, 1008, 0, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_016.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst005_017.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_018.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_019.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_020.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_021.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo002_excludes (r := [992, 944, 976, 944, 0, 896, 896, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst005_023.first_cover_on_original order) after

theorem typed_original_dispositions_05_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock05.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock05.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock05.extract 24 32).toList = [[1008, 1008, 1008, 944, 0, 896, 896, 0, 0, 0], [1008, 1008, 944, 944, 0, 896, 896, 0, 0, 0], [1008, 1008, 944, 976, 0, 896, 896, 0, 0, 0], [1020, 1020, 1008, 1008, 0, 896, 896, 0, 0, 0], [1008, 944, 976, 944, 0, 896, 896, 0, 0, 0], [1000, 1016, 1016, 896, 992, 0, 896, 0, 0, 0], [896, 992, 992, 992, 992, 0, 896, 0, 0, 0], [896, 1016, 1016, 992, 992, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_024.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_025.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_026.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_027.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo002_excludes (r := [1008, 944, 976, 944, 0, 896, 896, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_029.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_030.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_031.first_cover order) after

#print axioms typed_original_dispositions_05_000
#print axioms typed_original_dispositions_05_008
#print axioms typed_original_dispositions_05_016
#print axioms typed_original_dispositions_05_024
end FiniteTopology.R865TenTargetReplay
