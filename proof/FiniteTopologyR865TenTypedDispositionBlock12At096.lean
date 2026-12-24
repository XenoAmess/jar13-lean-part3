module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0196
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0524
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0452
public import FiniteTopologyR865OriginalTenGeometricDonors1424
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0304
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0392
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0144
public import FiniteTopologyR865OriginalTenGeometricDonors1324
public import FiniteTopologyR865OriginalTenGeometricDonors0316
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0004
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0008
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0052
public import FiniteTopologyR865TenOriginalFirstTwoWindow0023
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0976
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0900
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0440
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0496
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0020
public import FiniteTopologyR865OriginalTenGeometricDonors0860
public import FiniteTopologyR865OriginalTenGeometricDonors0608
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0200
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0160
public import FiniteTopologyR865OriginalTenGeometricDonors0100
public import FiniteTopologyR865TenOriginalFirstTwoWindow0119
public import FiniteTopologyR865TenOriginalFirstTwoWindow0091
public import FiniteTopologyR865OriginalTenGeometricDonors0260
public import FiniteTopologyR865TenOriginalFirstTwoWindow0082
public import FiniteTopologyR865TenOriginalFirstTwoWindow0058
public import FiniteTopologyR865OriginalTenImmediateOrdTwo007

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_12_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock12.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock12.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock12.extract 96 104).toList = [[784, 976, 864, 928, 0, 0, 768, 768, 0, 0], [784, 992, 992, 880, 0, 0, 768, 768, 0, 0], [784, 992, 992, 848, 0, 0, 768, 768, 0, 0], [784, 992, 880, 944, 0, 0, 768, 768, 0, 0], [784, 992, 880, 912, 0, 0, 768, 768, 0, 0], [784, 992, 880, 928, 0, 0, 768, 768, 0, 0], [784, 992, 848, 928, 0, 0, 768, 768, 0, 0], [800, 768, 992, 992, 992, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_096.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_097.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_098.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_099.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_100.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_101.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_102.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_103.first_cover order) after

theorem typed_original_dispositions_12_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock12.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock12.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock12.extract 104 112).toList = [[800, 768, 992, 992, 928, 0, 0, 768, 0, 0], [800, 768, 992, 992, 960, 0, 0, 768, 0, 0], [800, 768, 992, 928, 960, 0, 0, 768, 0, 0], [800, 768, 992, 960, 960, 0, 0, 768, 0, 0], [800, 768, 928, 960, 960, 0, 0, 768, 0, 0], [1020, 1020, 0, 896, 384, 640, 384, 0, 0, 0], [384, 1016, 1016, 0, 896, 384, 640, 0, 0, 0], [640, 1016, 1016, 0, 896, 384, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_104.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_105.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_106.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_107.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_108.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0023_excludes (r := [1020, 1020, 0, 896, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_110.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_111.excludes order after

theorem typed_original_dispositions_12_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock12.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock12.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock12.extract 112 120).toList = [[640, 384, 1008, 1008, 0, 896, 384, 0, 0, 0], [384, 384, 1008, 1008, 0, 896, 640, 0, 0, 0], [384, 640, 384, 992, 992, 0, 896, 0, 0, 0], [896, 1016, 1016, 0, 384, 640, 384, 0, 0, 0], [896, 384, 1008, 1008, 0, 384, 640, 0, 0, 0], [784, 272, 1008, 1008, 0, 0, 768, 768, 0, 0], [784, 272, 1008, 992, 0, 0, 768, 768, 0, 0], [784, 272, 992, 992, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_112.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_113.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_114.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_115.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_116.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_117.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_118.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_119.excludes order after

theorem typed_original_dispositions_12_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock12.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock12.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock12.extract 120 128).toList = [[800, 288, 768, 992, 992, 0, 0, 768, 0, 0], [800, 288, 768, 992, 960, 0, 0, 768, 0, 0], [800, 288, 768, 960, 960, 0, 0, 768, 0, 0], [800, 288, 288, 992, 992, 0, 0, 768, 0, 0], [800, 288, 288, 992, 960, 0, 0, 768, 0, 0], [800, 288, 288, 960, 960, 0, 0, 768, 0, 0], [136, 1008, 1016, 0, 896, 384, 640, 0, 0, 0], [136, 1016, 1016, 0, 896, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_120.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0119_excludes (r := [800, 288, 768, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0091_excludes (r := [800, 288, 768, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_123.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0082_excludes (r := [800, 288, 288, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0058_excludes (r := [800, 288, 288, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo007_excludes (r := [136, 1008, 1016, 0, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_127.excludes order after

#print axioms typed_original_dispositions_12_096
#print axioms typed_original_dispositions_12_104
#print axioms typed_original_dispositions_12_112
#print axioms typed_original_dispositions_12_120
end FiniteTopology.R865TenTargetReplay
