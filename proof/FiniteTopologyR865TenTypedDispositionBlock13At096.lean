module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors0612
public import FiniteTopologyR865OriginalTenGeometricDonors0740
public import FiniteTopologyR865OriginalTenGeometricDonors1400
public import FiniteTopologyR865OriginalTenGeometricDonors0576
public import FiniteTopologyR865OriginalTenGeometricDonors0524
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0308
public import FiniteTopologyR865OriginalTenGeometricDonors0696
public import FiniteTopologyR865OriginalTenGeometricDonors1324
public import FiniteTopologyR865OriginalTenGeometricDonors0488
public import FiniteTopologyR865OriginalTenGeometricDonors0492
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0172
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0220
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0044
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0020
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0060
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0248
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0260
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0440
public import FiniteTopologyR865OriginalTenGeometricDonors0264
public import FiniteTopologyR865TenOriginalFirstTwoWindow0083
public import FiniteTopologyR865TenOriginalFirstTwoWindow0043
public import FiniteTopologyR865TenOriginalFirstTwoWindow0092
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0760
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0668
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0144
public import FiniteTopologyR865TenOriginalFirstTwoWindow0049
public import FiniteTopologyR865TenOriginalFirstTwoWindow0120
public import FiniteTopologyR865TenOriginalFirstTwoWindow0029
public import FiniteTopologyR865TenOriginalFirstTwoWindow0063

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_13_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock13.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock13.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock13.extract 96 104).toList = [[896, 1008, 1008, 928, 0, 384, 640, 0, 0, 0], [896, 1008, 1008, 432, 0, 384, 640, 0, 0, 0], [896, 1008, 944, 976, 0, 384, 640, 0, 0, 0], [896, 1008, 944, 960, 0, 384, 640, 0, 0, 0], [896, 1008, 944, 720, 0, 384, 640, 0, 0, 0], [896, 1008, 928, 720, 0, 384, 640, 0, 0, 0], [896, 1008, 432, 720, 0, 384, 640, 0, 0, 0], [800, 288, 992, 992, 992, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_096.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_097.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_098.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_099.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_100.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_101.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_102.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_103.first_cover order) after

theorem typed_original_dispositions_13_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock13.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock13.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock13.extract 104 112).toList = [[800, 288, 992, 992, 928, 0, 0, 768, 0, 0], [800, 288, 992, 992, 960, 0, 0, 768, 0, 0], [800, 288, 992, 928, 960, 0, 0, 768, 0, 0], [800, 288, 992, 960, 960, 0, 0, 768, 0, 0], [800, 288, 928, 960, 960, 0, 0, 768, 0, 0], [800, 288, 960, 960, 960, 0, 0, 768, 0, 0], [784, 288, 960, 1008, 0, 0, 768, 768, 0, 0], [784, 288, 1008, 1008, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_104.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_105.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_106.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_107.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_108.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_109.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_110.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_111.first_cover order) after

theorem typed_original_dispositions_13_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock13.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock13.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock13.extract 112 120).toList = [[784, 288, 1008, 976, 0, 0, 768, 768, 0, 0], [784, 288, 1008, 992, 0, 0, 768, 768, 0, 0], [784, 288, 976, 992, 0, 0, 768, 768, 0, 0], [800, 320, 768, 992, 992, 0, 0, 768, 0, 0], [800, 320, 768, 992, 928, 0, 0, 768, 0, 0], [800, 320, 768, 992, 960, 0, 0, 768, 0, 0], [800, 320, 768, 928, 960, 0, 0, 768, 0, 0], [392, 1008, 1016, 0, 384, 640, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_112.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_113.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_114.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_115.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0083_excludes (r := [800, 320, 768, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0043_excludes (r := [800, 320, 768, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0092_excludes (r := [800, 320, 768, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_119.excludes order after

theorem typed_original_dispositions_13_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock13.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock13.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock13.extract 120 128).toList = [[392, 1016, 1016, 0, 384, 640, 640, 0, 0, 0], [400, 640, 992, 1008, 0, 384, 640, 0, 0, 0], [400, 640, 1008, 1008, 0, 384, 640, 0, 0, 0], [800, 320, 320, 992, 992, 0, 0, 768, 0, 0], [800, 320, 320, 992, 928, 0, 0, 768, 0, 0], [800, 320, 320, 992, 960, 0, 0, 768, 0, 0], [800, 320, 320, 928, 928, 0, 0, 768, 0, 0], [800, 320, 320, 928, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_120.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_121.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_122.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_123.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0049_excludes (r := [800, 320, 320, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0120_excludes (r := [800, 320, 320, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0029_excludes (r := [800, 320, 320, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0063_excludes (r := [800, 320, 320, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_13_096
#print axioms typed_original_dispositions_13_104
#print axioms typed_original_dispositions_13_112
#print axioms typed_original_dispositions_13_120
end FiniteTopology.R865TenTargetReplay
