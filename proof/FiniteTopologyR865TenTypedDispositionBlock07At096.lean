module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0512
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0104
public import FiniteTopologyR865OriginalTenGeometricDonors0936
public import FiniteTopologyR865OriginalTenGeometricDonors0128
public import FiniteTopologyR865OriginalTenGeometricDonors1100
public import FiniteTopologyR865TenOriginalFirstTwoWindow0074
public import FiniteTopologyR865OriginalTenGeometricDonors0032
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1624
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1572
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1528
public import FiniteTopologyR865OriginalTenImmediateOrdTwo005
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1364
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1152
public import FiniteTopologyR865OriginalTenImmediateCollapse000
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0896
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0976
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1024
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0416
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0600
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0072
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0256
public import FiniteTopologyR865OriginalTenGeometricDonors1456
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0228
public import FiniteTopologyR865OriginalTenGeometricDonors0600
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0332
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0196

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_07_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock07.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock07.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock07.extract 96 104).toList = [[448, 832, 1008, 1008, 704, 384, 0, 0, 0, 0], [416, 672, 288, 992, 992, 0, 896, 0, 0, 0], [800, 352, 608, 992, 992, 0, 0, 768, 0, 0], [800, 352, 608, 992, 928, 0, 0, 768, 0, 0], [800, 352, 608, 992, 960, 0, 0, 768, 0, 0], [800, 352, 608, 928, 928, 0, 0, 768, 0, 0], [800, 352, 608, 928, 960, 0, 0, 768, 0, 0], [800, 352, 608, 960, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_096.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_097.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_098.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_099.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_100.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0074_excludes (r := [800, 352, 608, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_102.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_103.first_cover order) after

theorem typed_original_dispositions_07_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock07.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock07.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock07.extract 104 112).toList = [[1016, 1016, 1016, 448, 704, 832, 0, 0, 0, 0], [1016, 1016, 984, 448, 704, 832, 0, 0, 0, 0], [1016, 1016, 968, 448, 704, 832, 0, 0, 0, 0], [1016, 984, 1000, 448, 704, 832, 0, 0, 0, 0], [1016, 984, 992, 448, 704, 832, 0, 0, 0, 0], [832, 1008, 1008, 1008, 448, 704, 0, 0, 0, 0], [832, 1008, 1008, 976, 448, 704, 0, 0, 0, 0], [984, 1000, 1008, 448, 704, 832, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_104.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_105.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_106.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo005_excludes (r := [1016, 984, 1000, 448, 704, 832, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo005_excludes (r := [1016, 984, 992, 448, 704, 832, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_109.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_110.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldCollapse000_excludes (r := [984, 1000, 1008, 448, 704, 832, 0, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_07_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock07.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock07.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock07.extract 112 120).toList = [[832, 1008, 976, 992, 448, 704, 0, 0, 0, 0], [416, 672, 992, 992, 992, 0, 896, 0, 0, 0], [392, 1008, 1016, 0, 896, 640, 640, 0, 0, 0], [392, 1016, 1016, 0, 896, 640, 640, 0, 0, 0], [400, 640, 992, 1008, 0, 896, 640, 0, 0, 0], [400, 640, 1008, 1008, 0, 896, 640, 0, 0, 0], [416, 640, 640, 992, 992, 0, 896, 0, 0, 0], [784, 304, 960, 1008, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_112.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_113.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_114.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_115.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_116.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_117.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_118.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_119.excludes order after

theorem typed_original_dispositions_07_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock07.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock07.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock07.extract 120 128).toList = [[784, 304, 960, 992, 0, 0, 768, 768, 0, 0], [784, 304, 1008, 1008, 0, 0, 768, 768, 0, 0], [784, 304, 1008, 976, 0, 0, 768, 768, 0, 0], [784, 304, 1008, 992, 0, 0, 768, 768, 0, 0], [784, 304, 976, 992, 0, 0, 768, 768, 0, 0], [784, 304, 992, 992, 0, 0, 768, 768, 0, 0], [800, 352, 768, 992, 992, 0, 0, 768, 0, 0], [800, 352, 768, 992, 928, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_120.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_121.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_122.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_123.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_124.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_125.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_126.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0074_excludes (r := [800, 352, 768, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_07_096
#print axioms typed_original_dispositions_07_104
#print axioms typed_original_dispositions_07_112
#print axioms typed_original_dispositions_07_120
end FiniteTopology.R865TenTargetReplay
