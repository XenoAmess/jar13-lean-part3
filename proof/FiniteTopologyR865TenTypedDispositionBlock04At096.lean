module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0388
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0132
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0256
public import FiniteTopologyR865OriginalTenGeometricDonors0816
public import FiniteTopologyR865TenOriginalFirstTwoWindow0072
public import FiniteTopologyR865TenOriginalFirstTwoWindow0045
public import FiniteTopologyR865TenOriginalFirstTwoWindow0079
public import FiniteTopologyR865TenOriginalFirstTwoWindow0027
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1184
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0600
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0652
public import FiniteTopologyR865OriginalTenGeometricDonors0988
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1020
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0528
public import FiniteTopologyR865OriginalTenGeometricDonors1208
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0328
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0228
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0216
public import FiniteTopologyR865TenOriginalFirstTwoWindow0107
public import FiniteTopologyR865TenOriginalFirstTwoWindow0112
public import FiniteTopologyR865TenOriginalFirstTwoWindow0080
public import FiniteTopologyR865TenOriginalFirstTwoWindow0100
public import FiniteTopologyR865OriginalTenGeometricDonors1560
public import FiniteTopologyR865OriginalTenGeometricDonors1432
public import FiniteTopologyR865OriginalTenGeometricDonors1472
public import FiniteTopologyR865OriginalTenGeometricDonors1256
public import FiniteTopologyR865OriginalTenGeometricDonors1344
public import FiniteTopologyR865OriginalTenImmediateOrdTwo002
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1252
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1108

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_04_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock04.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock04.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock04.extract 96 104).toList = [[304, 304, 1008, 976, 0, 0, 768, 768, 0, 0], [304, 304, 976, 976, 0, 0, 768, 768, 0, 0], [304, 304, 976, 992, 0, 0, 768, 768, 0, 0], [352, 352, 768, 992, 992, 0, 0, 768, 0, 0], [352, 352, 768, 992, 928, 0, 0, 768, 0, 0], [352, 352, 768, 928, 928, 0, 0, 768, 0, 0], [352, 352, 768, 928, 960, 0, 0, 768, 0, 0], [1020, 1020, 448, 448, 576, 640, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_096.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_097.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_098.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_099.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0072_excludes (r := [352, 352, 768, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0045_excludes (r := [352, 352, 768, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0079_excludes (r := [352, 352, 768, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0027_excludes (r := [1020, 1020, 448, 448, 576, 640, 0, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_04_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock04.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock04.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock04.extract 104 112).toList = [[640, 1016, 1016, 448, 448, 576, 0, 0, 0, 0], [144, 272, 992, 992, 0, 896, 896, 0, 0, 0], [144, 272, 992, 1008, 0, 896, 896, 0, 0, 0], [144, 272, 1008, 1008, 0, 896, 896, 0, 0, 0], [448, 1016, 1016, 448, 576, 640, 0, 0, 0, 0], [448, 640, 1008, 1008, 448, 576, 0, 0, 0, 0], [896, 160, 288, 992, 992, 0, 896, 0, 0, 0], [400, 400, 992, 992, 0, 640, 768, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_104.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_105.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_106.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_107.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_108.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_109.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_110.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_111.excludes order after

theorem typed_original_dispositions_04_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock04.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock04.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock04.extract 112 120).toList = [[400, 400, 992, 1008, 0, 640, 768, 0, 0, 0], [400, 400, 1008, 1008, 0, 640, 768, 0, 0, 0], [352, 352, 544, 992, 992, 0, 0, 768, 0, 0], [352, 352, 544, 992, 928, 0, 0, 768, 0, 0], [352, 352, 544, 992, 960, 0, 0, 768, 0, 0], [352, 352, 544, 928, 928, 0, 0, 768, 0, 0], [352, 352, 544, 928, 960, 0, 0, 768, 0, 0], [352, 352, 544, 960, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_112.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_113.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0107_excludes (r := [352, 352, 544, 992, 992, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0072_excludes (r := [352, 352, 544, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0112_excludes (r := [352, 352, 544, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0045_excludes (r := [352, 352, 544, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0080_excludes (r := [352, 352, 544, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0100_excludes (r := [352, 352, 544, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_04_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock04.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock04.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock04.extract 120 128).toList = [[1016, 1016, 984, 448, 448, 576, 0, 0, 0, 0], [1016, 1016, 968, 448, 448, 576, 0, 0, 0, 0], [1016, 984, 1000, 448, 448, 576, 0, 0, 0, 0], [1016, 984, 992, 448, 448, 576, 0, 0, 0, 0], [1016, 984, 736, 448, 448, 576, 0, 0, 0, 0], [1016, 1000, 976, 448, 448, 576, 0, 0, 0, 0], [144, 992, 992, 1008, 0, 896, 896, 0, 0, 0], [144, 992, 992, 944, 0, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_120.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_121.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_122.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_123.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_124.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo002_excludes (r := [1016, 1000, 976, 448, 448, 576, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_126.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_127.excludes order after

#print axioms typed_original_dispositions_04_096
#print axioms typed_original_dispositions_04_104
#print axioms typed_original_dispositions_04_112
#print axioms typed_original_dispositions_04_120
end FiniteTopology.R865TenTargetReplay
