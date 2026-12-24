module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0492
public import FiniteTopologyR865OriginalTenGeometricDonors0804
public import FiniteTopologyR865OriginalTenGeometricDonors1516
public import FiniteTopologyR865OriginalTenGeometricDonors0496
public import FiniteTopologyR865OriginalTenGeometricDonors1408
public import FiniteTopologyR865OriginalTenGeometricDonors0972
public import FiniteTopologyR865OriginalTenGeometricDonors0200
public import FiniteTopologyR865TenOriginalFirstTwoWindow0127
public import FiniteTopologyR865OriginalTenGeometricDonors0080
public import FiniteTopologyR865OriginalTenGeometricDonors0976
public import FiniteTopologyR865OriginalTenGeometricDonors1148
public import FiniteTopologyR865TenOriginalFirstCoverClosedImage030_012
public import FiniteTopologyR865OriginalTenGeometricDonors0084
public import FiniteTopologyR865OriginalTenGeometricDonors1060
public import FiniteTopologyR865TenOriginalFirstTwoWindow0034
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1296
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0972
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1172
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0916
public import FiniteTopologyR865OriginalTenGeometricDonors1028
public import FiniteTopologyR865OriginalTenGeometricDonors0336
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0240
public import FiniteTopologyR865OriginalTenGeometricDonors1484
public import FiniteTopologyR865OriginalTenGeometricDonors1424
public import FiniteTopologyR865TenOriginalFirstTwoWindow0117

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_30_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock30.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock30.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock30.extract 0 8).toList = [[912, 144, 992, 992, 0, 896, 768, 0, 0, 0], [912, 144, 992, 1008, 0, 896, 768, 0, 0, 0], [912, 144, 1008, 1008, 0, 896, 768, 0, 0, 0], [928, 160, 768, 992, 992, 0, 896, 0, 0, 0], [960, 448, 1008, 1008, 576, 384, 0, 0, 0, 0], [864, 352, 96, 992, 992, 0, 0, 768, 0, 0], [864, 352, 96, 992, 928, 0, 0, 768, 0, 0], [864, 352, 96, 928, 928, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_000.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_001.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_002.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_003.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_004.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_005.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_006.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0127_excludes (r := [864, 352, 96, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_30_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock30.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock30.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock30.extract 8 16).toList = [[864, 352, 96, 928, 960, 0, 0, 768, 0, 0], [864, 800, 96, 992, 992, 0, 0, 768, 0, 0], [864, 800, 96, 992, 928, 0, 0, 768, 0, 0], [864, 800, 96, 992, 960, 0, 0, 768, 0, 0], [864, 800, 96, 928, 928, 0, 0, 768, 0, 0], [864, 800, 96, 928, 960, 0, 0, 768, 0, 0], [864, 800, 96, 960, 960, 0, 0, 768, 0, 0], [1020, 1020, 960, 448, 576, 640, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_008.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_009.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_010.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_011.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_012.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_013.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_014.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0034_excludes (r := [1020, 1020, 960, 448, 576, 640, 0, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_30_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock30.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock30.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock30.extract 16 24).toList = [[640, 1016, 1016, 960, 448, 576, 0, 0, 0, 0], [576, 640, 1008, 1008, 960, 448, 0, 0, 0, 0], [448, 1016, 1016, 960, 576, 640, 0, 0, 0, 0], [448, 640, 1008, 1008, 960, 576, 0, 0, 0, 0], [960, 1016, 1016, 448, 576, 640, 0, 0, 0, 0], [960, 640, 1008, 1008, 448, 576, 0, 0, 0, 0], [928, 160, 288, 992, 992, 0, 896, 0, 0, 0], [912, 400, 992, 992, 0, 640, 768, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_016.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_017.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_018.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_019.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_020.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_021.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_022.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_023.excludes order after

theorem typed_original_dispositions_30_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock30.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock30.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock30.extract 24 32).toList = [[912, 400, 992, 1008, 0, 640, 768, 0, 0, 0], [912, 400, 1008, 1008, 0, 640, 768, 0, 0, 0], [864, 352, 544, 992, 992, 0, 0, 768, 0, 0], [864, 352, 544, 992, 928, 0, 0, 768, 0, 0], [864, 352, 544, 992, 960, 0, 0, 768, 0, 0], [864, 352, 544, 928, 928, 0, 0, 768, 0, 0], [864, 352, 544, 928, 960, 0, 0, 768, 0, 0], [864, 352, 544, 960, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_024.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_025.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_026.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_027.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_028.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0117_excludes (r := [864, 352, 544, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_030.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_031.first_cover order) after

#print axioms typed_original_dispositions_30_000
#print axioms typed_original_dispositions_30_008
#print axioms typed_original_dispositions_30_016
#print axioms typed_original_dispositions_30_024
end FiniteTopology.R865TenTargetReplay
