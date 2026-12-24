module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0608
public import FiniteTopologyR865OriginalTenGeometricDonors1412
public import FiniteTopologyR865OriginalTenGeometricDonors1336
public import FiniteTopologyR865OriginalTenGeometricDonors0400
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0404
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0240
public import FiniteTopologyR865OriginalTenGeometricDonors1228
public import FiniteTopologyR865OriginalTenGeometricDonors0500
public import FiniteTopologyR865TenOriginalFirstTwoWindow0099
public import FiniteTopologyR865OriginalTenGeometricDonors1072
public import FiniteTopologyR865OriginalTenGeometricDonors0900
public import FiniteTopologyR865OriginalTenGeometricDonors0476
public import FiniteTopologyR865OriginalTenGeometricDonors0556
public import FiniteTopologyR865OriginalTenGeometricDonors0588
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0356
public import FiniteTopologyR865OriginalTenGeometricDonors1468
public import FiniteTopologyR865OriginalTenGeometricDonors0656
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0272
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0248
public import FiniteTopologyR865OriginalTenGeometricDonors0208
public import FiniteTopologyR865OriginalTenGeometricDonors0088
public import FiniteTopologyR865OriginalTenGeometricDonors0304
public import FiniteTopologyR865TenOriginalFirstTwoWindow0056
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0012
public import FiniteTopologyR865TenOriginalFirstTwoWindow0089
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0016

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_32_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock32.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock32.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock32.extract 96 104).toList = [[816, 976, 992, 848, 0, 0, 768, 768, 0, 0], [816, 976, 880, 944, 0, 0, 768, 768, 0, 0], [816, 976, 880, 912, 0, 0, 768, 768, 0, 0], [816, 976, 880, 928, 0, 0, 768, 768, 0, 0], [816, 976, 864, 912, 0, 0, 768, 768, 0, 0], [816, 976, 864, 928, 0, 0, 768, 768, 0, 0], [864, 768, 992, 992, 992, 0, 0, 768, 0, 0], [864, 768, 992, 992, 928, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_096.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_097.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_098.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_099.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_100.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_101.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_102.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_103.first_cover order) after

theorem typed_original_dispositions_32_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock32.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock32.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock32.extract 104 112).toList = [[864, 768, 992, 928, 928, 0, 0, 768, 0, 0], [864, 768, 992, 928, 960, 0, 0, 768, 0, 0], [864, 768, 928, 960, 928, 0, 0, 768, 0, 0], [904, 1008, 1016, 0, 384, 640, 384, 0, 0, 0], [904, 1016, 1016, 0, 384, 640, 384, 0, 0, 0], [912, 384, 992, 1008, 0, 384, 640, 0, 0, 0], [912, 384, 1008, 1008, 0, 384, 640, 0, 0, 0], [816, 272, 960, 1008, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_104.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_105.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0099_excludes (r := [864, 768, 928, 960, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_107.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_108.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_109.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_110.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_111.first_cover order) after

theorem typed_original_dispositions_32_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock32.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock32.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock32.extract 112 120).toList = [[816, 272, 960, 992, 0, 0, 768, 768, 0, 0], [816, 272, 1008, 1008, 0, 0, 768, 768, 0, 0], [816, 272, 1008, 976, 0, 0, 768, 768, 0, 0], [816, 272, 1008, 992, 0, 0, 768, 768, 0, 0], [816, 272, 976, 992, 0, 0, 768, 768, 0, 0], [816, 272, 992, 992, 0, 0, 768, 768, 0, 0], [864, 288, 768, 992, 992, 0, 0, 768, 0, 0], [864, 288, 768, 992, 928, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_112.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_113.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_114.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_115.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_116.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_117.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_118.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_119.first_cover order) after

theorem typed_original_dispositions_32_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock32.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock32.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock32.extract 120 128).toList = [[864, 288, 768, 992, 960, 0, 0, 768, 0, 0], [864, 288, 768, 928, 960, 0, 0, 768, 0, 0], [864, 288, 768, 960, 960, 0, 0, 768, 0, 0], [864, 288, 288, 992, 992, 0, 0, 768, 0, 0], [864, 288, 288, 992, 928, 0, 0, 768, 0, 0], [864, 288, 288, 992, 960, 0, 0, 768, 0, 0], [864, 288, 288, 928, 960, 0, 0, 768, 0, 0], [864, 288, 288, 960, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_120.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0056_excludes (r := [864, 288, 768, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_122.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_123.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_124.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_125.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0089_excludes (r := [864, 288, 288, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_127.excludes order after

#print axioms typed_original_dispositions_32_096
#print axioms typed_original_dispositions_32_104
#print axioms typed_original_dispositions_32_112
#print axioms typed_original_dispositions_32_120
end FiniteTopology.R865TenTargetReplay
