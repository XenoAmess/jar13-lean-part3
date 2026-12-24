module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenImmediateOrdTwo007
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0452
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0020
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0332
public import FiniteTopologyR865OriginalTenGeometricDonors0696
public import FiniteTopologyR865OriginalTenGeometricDonors0260
public import FiniteTopologyR865TenOriginalFirstTwoWindow0048
public import FiniteTopologyR865TenOriginalFirstTwoWindow0120
public import FiniteTopologyR865TenOriginalFirstTwoWindow0062
public import FiniteTopologyR865TenOriginalFirstTwoWindow0029
public import FiniteTopologyR865OriginalTenGeometricDonors1436
public import FiniteTopologyR865OriginalTenGeometricDonors1264
public import FiniteTopologyR865OriginalTenGeometricDonors0360
public import FiniteTopologyR865OriginalTenGeometricDonors1064
public import FiniteTopologyR865OriginalTenGeometricDonors0436
public import FiniteTopologyR865OriginalTenGeometricDonors0152
public import FiniteTopologyR865TenOriginalFirstTwoWindow0092
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0904
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0456
public import FiniteTopologyR865TenOriginalFirstTwoWindow0102
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0408
public import FiniteTopologyR865OriginalTenGeometricDonors0612
public import FiniteTopologyR865OriginalTenGeometricDonors1044
public import FiniteTopologyR865TenOriginalFirstTwoWindow0083

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_13_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock13.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock13.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock13.extract 0 8).toList = [[640, 144, 992, 1008, 0, 896, 384, 0, 0, 0], [640, 144, 1008, 1008, 0, 896, 384, 0, 0, 0], [384, 640, 160, 992, 992, 0, 896, 0, 0, 0], [896, 144, 992, 1008, 0, 384, 640, 0, 0, 0], [896, 144, 1008, 1008, 0, 384, 640, 0, 0, 0], [800, 288, 320, 992, 992, 0, 0, 768, 0, 0], [800, 288, 320, 992, 928, 0, 0, 768, 0, 0], [800, 288, 320, 992, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo007_excludes (r := [640, 144, 992, 1008, 0, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_001.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_002.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_003.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_004.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_005.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0048_excludes (r := [800, 288, 320, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0120_excludes (r := [800, 288, 320, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_13_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock13.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock13.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock13.extract 8 16).toList = [[800, 288, 320, 928, 960, 0, 0, 768, 0, 0], [800, 288, 320, 960, 960, 0, 0, 768, 0, 0], [1020, 1020, 0, 896, 384, 640, 768, 0, 0, 0], [768, 1016, 1016, 0, 896, 384, 640, 0, 0, 0], [640, 768, 1008, 1008, 0, 896, 384, 0, 0, 0], [384, 640, 768, 992, 992, 0, 896, 0, 0, 0], [896, 1016, 1016, 0, 384, 640, 768, 0, 0, 0], [896, 768, 1008, 1008, 0, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0062_excludes (r := [800, 288, 320, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0029_excludes (r := [800, 288, 320, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_010.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_011.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_012.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_013.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_014.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_015.first_cover order) after

theorem typed_original_dispositions_13_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock13.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock13.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock13.extract 16 24).toList = [[800, 288, 544, 992, 992, 0, 0, 768, 0, 0], [800, 288, 544, 992, 960, 0, 0, 768, 0, 0], [800, 288, 544, 960, 960, 0, 0, 768, 0, 0], [264, 1008, 1016, 0, 896, 384, 640, 0, 0, 0], [264, 1016, 1016, 0, 896, 384, 640, 0, 0, 0], [640, 272, 992, 1008, 0, 896, 384, 0, 0, 0], [640, 272, 1008, 1008, 0, 896, 384, 0, 0, 0], [384, 272, 992, 1008, 0, 896, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_016.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0048_excludes (r := [800, 288, 544, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0092_excludes (r := [800, 288, 544, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo007_excludes (r := [264, 1008, 1016, 0, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_020.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo007_excludes (r := [640, 272, 992, 1008, 0, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_022.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo007_excludes (r := [384, 272, 992, 1008, 0, 896, 640, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_13_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock13.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock13.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock13.extract 24 32).toList = [[384, 272, 1008, 1008, 0, 896, 640, 0, 0, 0], [384, 640, 288, 992, 992, 0, 896, 0, 0, 0], [896, 272, 992, 1008, 0, 384, 640, 0, 0, 0], [896, 272, 1008, 1008, 0, 384, 640, 0, 0, 0], [800, 288, 576, 992, 992, 0, 0, 768, 0, 0], [800, 288, 576, 992, 928, 0, 0, 768, 0, 0], [800, 288, 576, 992, 960, 0, 0, 768, 0, 0], [800, 288, 576, 928, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_024.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0102_excludes (r := [384, 640, 288, 992, 992, 0, 896, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_026.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_027.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_028.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0083_excludes (r := [800, 288, 576, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0083_excludes (r := [800, 288, 576, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0092_excludes (r := [800, 288, 576, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_13_000
#print axioms typed_original_dispositions_13_008
#print axioms typed_original_dispositions_13_016
#print axioms typed_original_dispositions_13_024
end FiniteTopology.R865TenTargetReplay
