module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0968
public import FiniteTopologyR865OriginalTenGeometricDonors0992
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0712
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0868
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0512
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0476
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0536
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1152
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0940
public import FiniteTopologyR865OriginalTenGeometricDonors1572
public import FiniteTopologyR865OriginalTenGeometricDonors1104
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0832
public import FiniteTopologyR865TenOldFirstTwo008_108
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0516
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0576
public import FiniteTopologyR865OriginalTenGeometricDonors0996
public import FiniteTopologyR865OriginalTenGeometricDonors0692
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0644
public import FiniteTopologyR865OriginalTenGeometricDonors1212
public import FiniteTopologyR865OriginalTenGeometricDonors0348
public import FiniteTopologyR865OriginalTenGeometricDonors1164
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0060
public import FiniteTopologyR865OriginalTenGeometricDonors0488
public import FiniteTopologyR865OriginalTenGeometricDonors0248
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0036
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0004
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0072
public import FiniteTopologyR865OriginalTenImmediateOrdTwo006

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_08_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock08.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock08.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock08.extract 96 104).toList = [[400, 992, 1008, 944, 0, 896, 640, 0, 0, 0], [400, 992, 1008, 976, 0, 896, 640, 0, 0, 0], [400, 992, 1008, 960, 0, 896, 640, 0, 0, 0], [400, 992, 1008, 720, 0, 896, 640, 0, 0, 0], [400, 992, 944, 976, 0, 896, 640, 0, 0, 0], [400, 992, 944, 960, 0, 896, 640, 0, 0, 0], [400, 992, 944, 720, 0, 896, 640, 0, 0, 0], [400, 1008, 1008, 1008, 0, 896, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_096.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_097.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_098.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_099.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_100.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_101.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_102.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_103.excludes order after

theorem typed_original_dispositions_08_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock08.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock08.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock08.extract 104 112).toList = [[400, 1008, 1008, 944, 0, 896, 640, 0, 0, 0], [400, 1008, 1008, 976, 0, 896, 640, 0, 0, 0], [400, 1008, 1008, 960, 0, 896, 640, 0, 0, 0], [400, 1008, 1008, 720, 0, 896, 640, 0, 0, 0], [400, 1008, 944, 976, 0, 896, 640, 0, 0, 0], [400, 1008, 944, 960, 0, 896, 640, 0, 0, 0], [400, 1008, 944, 720, 0, 896, 640, 0, 0, 0], [416, 640, 992, 992, 992, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_104.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_105.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_106.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_107.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.oldFirstTwo_008_108_excludes order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_109.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_110.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_111.excludes order after

theorem typed_original_dispositions_08_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock08.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock08.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock08.extract 112 120).toList = [[448, 1008, 1008, 992, 704, 320, 0, 0, 0, 0], [448, 1008, 1008, 864, 704, 320, 0, 0, 0, 0], [448, 1008, 976, 992, 704, 320, 0, 0, 0, 0], [448, 1008, 976, 864, 704, 320, 0, 0, 0, 0], [800, 352, 992, 992, 992, 0, 0, 768, 0, 0], [800, 352, 992, 992, 928, 0, 0, 768, 0, 0], [800, 352, 992, 992, 960, 0, 0, 768, 0, 0], [800, 352, 992, 928, 928, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_112.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_113.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_114.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_115.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_116.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_117.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_118.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_119.excludes order after

theorem typed_original_dispositions_08_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock08.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock08.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock08.extract 120 128).toList = [[800, 352, 992, 928, 960, 0, 0, 768, 0, 0], [800, 352, 992, 960, 960, 0, 0, 768, 0, 0], [800, 352, 928, 928, 960, 0, 0, 768, 0, 0], [800, 352, 928, 960, 960, 0, 0, 768, 0, 0], [800, 352, 960, 960, 960, 0, 0, 768, 0, 0], [1020, 1020, 448, 704, 768, 192, 0, 0, 0, 0], [192, 1016, 1016, 448, 704, 768, 0, 0, 0, 0], [768, 1016, 1016, 448, 704, 192, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_120.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_121.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_122.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_123.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_124.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo006_excludes (r := [1020, 1020, 448, 704, 768, 192, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo006_excludes (r := [192, 1016, 1016, 448, 704, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo006_excludes (r := [768, 1016, 1016, 448, 704, 192, 0, 0, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_08_096
#print axioms typed_original_dispositions_08_104
#print axioms typed_original_dispositions_08_112
#print axioms typed_original_dispositions_08_120
end FiniteTopology.R865TenTargetReplay
