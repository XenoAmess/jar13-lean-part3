module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1404
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1360
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1104
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors002_110
public import FiniteTopologyR865OriginalTenGeometricDonors1260
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0816
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0896
public import FiniteTopologyR865OriginalTenGeometricDonors1452
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0256
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors003_109
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0388
public import FiniteTopologyR865OriginalTenGeometricDonors0816
public import FiniteTopologyR865TenOriginalFirstTwoWindow0113
public import FiniteTopologyR865TenOriginalFirstTwoWindow0080
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0976
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1024
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0416
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0600
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0496
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0524
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0080
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0300
public import FiniteTopologyR865OriginalTenGeometricDonors1456
public import FiniteTopologyR865TenOriginalFirstTwoWindow0114
public import FiniteTopologyR865TenOriginalFirstTwoWindow0118
public import FiniteTopologyR865OriginalTenGeometricDonors0128

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_07_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock07.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock07.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock07.extract 0 8).toList = [[984, 1008, 1000, 448, 704, 448, 0, 0, 0, 0], [400, 992, 992, 1008, 0, 896, 896, 0, 0, 0], [400, 992, 992, 944, 0, 896, 896, 0, 0, 0], [400, 992, 1008, 1008, 0, 896, 896, 0, 0, 0], [400, 992, 1008, 944, 0, 896, 896, 0, 0, 0], [400, 992, 944, 976, 0, 896, 896, 0, 0, 0], [400, 1008, 1008, 1008, 0, 896, 896, 0, 0, 0], [400, 1008, 1008, 944, 0, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_000.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_001.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_002.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst007_003.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_004.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_005.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst007_006.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_007.first_cover order) after

theorem typed_original_dispositions_07_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock07.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock07.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock07.extract 8 16).toList = [[400, 1008, 944, 976, 0, 896, 896, 0, 0, 0], [416, 896, 992, 992, 992, 0, 896, 0, 0, 0], [784, 800, 960, 1008, 0, 0, 768, 768, 0, 0], [784, 800, 1008, 1008, 0, 0, 768, 768, 0, 0], [784, 800, 1008, 976, 0, 0, 768, 768, 0, 0], [784, 800, 976, 992, 0, 0, 768, 768, 0, 0], [800, 832, 768, 992, 992, 0, 0, 768, 0, 0], [800, 832, 768, 992, 928, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_008.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_009.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_010.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst007_011.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_012.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_013.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_014.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0113_excludes (r := [800, 832, 768, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_07_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock07.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock07.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock07.extract 16 24).toList = [[800, 832, 768, 928, 960, 0, 0, 768, 0, 0], [392, 1008, 1016, 0, 896, 384, 640, 0, 0, 0], [392, 1016, 1016, 0, 896, 384, 640, 0, 0, 0], [400, 640, 992, 1008, 0, 896, 384, 0, 0, 0], [400, 640, 1008, 1008, 0, 896, 384, 0, 0, 0], [400, 384, 992, 1008, 0, 896, 640, 0, 0, 0], [400, 384, 1008, 1008, 0, 896, 640, 0, 0, 0], [416, 384, 640, 992, 992, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0080_excludes (r := [800, 832, 768, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_017.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_018.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_019.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_020.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_021.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_022.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_023.excludes order after

theorem typed_original_dispositions_07_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock07.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock07.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock07.extract 24 32).toList = [[896, 400, 992, 1008, 0, 384, 640, 0, 0, 0], [896, 400, 1008, 1008, 0, 384, 640, 0, 0, 0], [800, 832, 288, 992, 992, 0, 0, 768, 0, 0], [800, 832, 288, 992, 928, 0, 0, 768, 0, 0], [800, 832, 288, 992, 960, 0, 0, 768, 0, 0], [800, 832, 288, 928, 960, 0, 0, 768, 0, 0], [800, 832, 288, 960, 960, 0, 0, 768, 0, 0], [800, 352, 288, 992, 992, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_024.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_025.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_026.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0113_excludes (r := [800, 832, 288, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0114_excludes (r := [800, 832, 288, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0118_excludes (r := [800, 832, 288, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0080_excludes (r := [800, 832, 288, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_031.first_cover order) after

#print axioms typed_original_dispositions_07_000
#print axioms typed_original_dispositions_07_008
#print axioms typed_original_dispositions_07_016
#print axioms typed_original_dispositions_07_024
end FiniteTopology.R865TenTargetReplay
