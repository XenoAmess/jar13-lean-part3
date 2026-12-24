module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenImmediateOrdTwo006
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0940
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0536
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0448
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0476
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0116
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0360
public import FiniteTopologyR865TenOriginalFirstTwoWindow0108
public import FiniteTopologyR865TenOriginalFirstTwoWindow0114
public import FiniteTopologyR865TenOriginalFirstTwoWindow0082
public import FiniteTopologyR865TenOriginalFirstTwoWindow0090
public import FiniteTopologyR865OriginalTenGeometricDonors1104
public import FiniteTopologyR865OriginalTenGeometricDonors1044
public import FiniteTopologyR865TenOriginalFirstTwoWindow0028
public import FiniteTopologyR865TenOriginalFirstTwoWindow0048
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0432
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0004
public import FiniteTopologyR865OriginalTenGeometricDonors0516
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0352
public import FiniteTopologyR865OriginalTenGeometricDonors1456
public import FiniteTopologyR865OriginalTenGeometricDonors0600
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0332
public import FiniteTopologyR865OriginalTenGeometricDonors0520
public import FiniteTopologyR865OriginalTenGeometricDonors0036
public import FiniteTopologyR865TenOriginalFirstTwoWindow0119

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_09_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock09.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock09.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock09.extract 0 8).toList = [[768, 192, 1008, 1008, 448, 704, 0, 0, 0, 0], [704, 1016, 1016, 448, 768, 192, 0, 0, 0, 0], [704, 192, 1008, 1008, 448, 768, 0, 0, 0, 0], [400, 528, 992, 992, 0, 896, 384, 0, 0, 0], [400, 528, 992, 1008, 0, 896, 384, 0, 0, 0], [400, 528, 1008, 1008, 0, 896, 384, 0, 0, 0], [416, 544, 384, 992, 992, 0, 896, 0, 0, 0], [448, 704, 1008, 1008, 768, 192, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo006_excludes (r := [768, 192, 1008, 1008, 448, 704, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_001.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_002.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo006_excludes (r := [400, 528, 992, 992, 0, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_004.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_005.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_006.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_007.excludes order after

theorem typed_original_dispositions_09_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock09.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock09.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock09.extract 8 16).toList = [[352, 608, 96, 992, 992, 0, 0, 768, 0, 0], [352, 608, 96, 992, 928, 0, 0, 768, 0, 0], [352, 608, 96, 928, 928, 0, 0, 768, 0, 0], [352, 608, 96, 928, 960, 0, 0, 768, 0, 0], [800, 832, 96, 992, 992, 0, 0, 768, 0, 0], [800, 832, 96, 992, 928, 0, 0, 768, 0, 0], [800, 832, 96, 928, 928, 0, 0, 768, 0, 0], [800, 832, 96, 928, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0108_excludes (r := [352, 608, 96, 992, 992, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0114_excludes (r := [352, 608, 96, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0082_excludes (r := [352, 608, 96, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0090_excludes (r := [352, 608, 96, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric009_012.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric009_013.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0028_excludes (r := [800, 832, 96, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0048_excludes (r := [800, 832, 96, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_09_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock09.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock09.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock09.extract 16 24).toList = [[1020, 1020, 448, 704, 768, 768, 0, 0, 0, 0], [768, 1016, 1016, 448, 704, 768, 0, 0, 0, 0], [768, 768, 1008, 1008, 448, 704, 0, 0, 0, 0], [704, 1016, 1016, 448, 768, 768, 0, 0, 0, 0], [704, 768, 1008, 1008, 448, 768, 0, 0, 0, 0], [416, 544, 544, 992, 992, 0, 896, 0, 0, 0], [304, 560, 960, 960, 0, 0, 768, 768, 0, 0], [304, 560, 960, 1008, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo006_excludes (r := [1020, 1020, 448, 704, 768, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo006_excludes (r := [768, 1016, 1016, 448, 704, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo006_excludes (r := [768, 768, 1008, 1008, 448, 704, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_019.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_020.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_021.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo006_excludes (r := [304, 560, 960, 960, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric009_023.first_cover order) after

theorem typed_original_dispositions_09_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock09.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock09.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock09.extract 24 32).toList = [[304, 560, 960, 976, 0, 0, 768, 768, 0, 0], [304, 560, 1008, 1008, 0, 0, 768, 768, 0, 0], [304, 560, 1008, 976, 0, 0, 768, 768, 0, 0], [304, 560, 976, 976, 0, 0, 768, 768, 0, 0], [304, 560, 976, 992, 0, 0, 768, 768, 0, 0], [352, 608, 768, 992, 992, 0, 0, 768, 0, 0], [352, 608, 768, 992, 928, 0, 0, 768, 0, 0], [352, 608, 768, 928, 928, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_024.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric009_025.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric009_026.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_027.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric009_028.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric009_029.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric009_030.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0119_excludes (r := [352, 608, 768, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_09_000
#print axioms typed_original_dispositions_09_008
#print axioms typed_original_dispositions_09_016
#print axioms typed_original_dispositions_09_024
end FiniteTopology.R865TenTargetReplay
