module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0532
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0568
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0056
public import FiniteTopologyR865OriginalTenGeometricDonors0932
public import FiniteTopologyR865TenOriginalFirstTwoWindow0108
public import FiniteTopologyR865OriginalTenGeometricDonors1092
public import FiniteTopologyR865TenOriginalFirstTwoWindow0112
public import FiniteTopologyR865TenOriginalFirstTwoWindow0073
public import FiniteTopologyR865TenOriginalFirstTwoWindow0113
public import FiniteTopologyR865TenOriginalFirstTwoWindow0032
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1284
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1148
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0792
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1224
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0692
public import FiniteTopologyR865OriginalTenGeometricDonors0856
public import FiniteTopologyR865OriginalTenGeometricDonors0992
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0572
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0060
public import FiniteTopologyR865TenOriginalFirstTwoWindow0102
public import FiniteTopologyR865TenOriginalFirstTwoWindow0106
public import FiniteTopologyR865OriginalTenGeometricDonors1640
public import FiniteTopologyR865OriginalTenGeometricDonors1588
public import FiniteTopologyR865OriginalTenGeometricDonors1532
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1404
public import FiniteTopologyR865OriginalTenGeometricDonors1348
public import FiniteTopologyR865OriginalTenGeometricDonors1308
public import FiniteTopologyR865OriginalTenGeometricDonors1096

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_06_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock06.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock06.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock06.extract 96 104).toList = [[400, 400, 992, 1008, 0, 896, 640, 0, 0, 0], [400, 400, 1008, 1008, 0, 896, 640, 0, 0, 0], [416, 416, 640, 992, 992, 0, 896, 0, 0, 0], [352, 800, 352, 992, 992, 0, 0, 768, 0, 0], [352, 800, 352, 992, 928, 0, 0, 768, 0, 0], [352, 800, 352, 992, 960, 0, 0, 768, 0, 0], [352, 800, 352, 928, 928, 0, 0, 768, 0, 0], [352, 800, 352, 928, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_096.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_097.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_098.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_099.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0108_excludes (r := [352, 800, 352, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_101.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0112_excludes (r := [352, 800, 352, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0073_excludes (r := [352, 800, 352, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_06_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock06.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock06.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock06.extract 104 112).toList = [[352, 800, 352, 960, 960, 0, 0, 768, 0, 0], [1020, 1020, 448, 704, 448, 768, 0, 0, 0, 0], [768, 1016, 1016, 448, 704, 448, 0, 0, 0, 0], [448, 1016, 1016, 448, 704, 768, 0, 0, 0, 0], [448, 768, 1008, 1008, 448, 704, 0, 0, 0, 0], [704, 1016, 1016, 448, 448, 768, 0, 0, 0, 0], [400, 528, 992, 992, 0, 896, 896, 0, 0, 0], [400, 528, 992, 1008, 0, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0113_excludes (r := [352, 800, 352, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0032_excludes (r := [1020, 1020, 448, 704, 448, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_106.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_107.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_108.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_109.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_110.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_111.first_cover order) after

theorem typed_original_dispositions_06_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock06.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock06.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock06.extract 112 120).toList = [[400, 528, 1008, 1008, 0, 896, 896, 0, 0, 0], [704, 448, 1008, 1008, 448, 768, 0, 0, 0, 0], [416, 896, 544, 992, 992, 0, 896, 0, 0, 0], [448, 448, 1008, 1008, 704, 768, 0, 0, 0, 0], [416, 416, 544, 992, 992, 0, 896, 0, 0, 0], [352, 608, 352, 992, 992, 0, 0, 768, 0, 0], [352, 608, 352, 992, 928, 0, 0, 768, 0, 0], [352, 608, 352, 928, 928, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_112.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_113.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_114.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_115.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_116.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0102_excludes (r := [352, 608, 352, 992, 992, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0106_excludes (r := [352, 608, 352, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0113_excludes (r := [352, 608, 352, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_06_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock06.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock06.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock06.extract 120 128).toList = [[352, 608, 352, 928, 960, 0, 0, 768, 0, 0], [1016, 1016, 1000, 448, 704, 448, 0, 0, 0, 0], [1016, 1016, 968, 448, 704, 448, 0, 0, 0, 0], [1016, 984, 1000, 448, 704, 448, 0, 0, 0, 0], [1016, 984, 992, 448, 704, 448, 0, 0, 0, 0], [1016, 1000, 976, 448, 704, 448, 0, 0, 0, 0], [448, 1008, 1008, 976, 448, 704, 0, 0, 0, 0], [448, 1008, 976, 992, 448, 704, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0073_excludes (r := [352, 608, 352, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_121.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_122.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_123.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_124.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_125.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_126.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_127.first_cover order) after

#print axioms typed_original_dispositions_06_096
#print axioms typed_original_dispositions_06_104
#print axioms typed_original_dispositions_06_112
#print axioms typed_original_dispositions_06_120
end FiniteTopology.R865TenTargetReplay
