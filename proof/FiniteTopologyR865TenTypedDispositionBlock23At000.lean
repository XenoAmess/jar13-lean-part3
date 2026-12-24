module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstTwoWindow0101
public import FiniteTopologyR865TenOriginalFirstTwoWindow0089
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1592
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0344
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1632
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0068
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1708
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1676
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1640
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1576
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1556
public import FiniteTopologyR865OriginalTenGeometricDonors1188
public import FiniteTopologyR865OriginalTenGeometricDonors0876
public import FiniteTopologyR865OriginalTenGeometricDonors1016
public import FiniteTopologyR865OriginalTenGeometricDonors0880
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0848
public import FiniteTopologyR865OriginalTenGeometricDonors0784
public import FiniteTopologyR865OriginalTenGeometricDonors0536
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0508
public import FiniteTopologyR865OriginalTenGeometricDonors1440
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors010_034
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors031_079
public import FiniteTopologyR865OriginalTenGeometricDonors1364
public import FiniteTopologyR865OriginalTenGeometricDonors0456
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors019_039
public import FiniteTopologyR865OriginalTenGeometricDonors0284
public import FiniteTopologyR865OriginalTenGeometricDonors0172
public import FiniteTopologyR865OriginalTenGeometricDonors1068
public import FiniteTopologyR865OriginalTenGeometricDonors1132

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_23_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock23.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock23.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock23.extract 0 8).toList = [[976, 1016, 1016, 832, 320, 960, 0, 768, 0, 0], [976, 1016, 1000, 832, 320, 960, 0, 768, 0, 0], [832, 976, 1008, 1008, 320, 960, 0, 768, 0, 0], [832, 320, 960, 960, 960, 960, 0, 768, 0, 0], [832, 320, 1008, 1008, 960, 960, 0, 768, 0, 0], [1020, 1020, 832, 320, 960, 960, 0, 768, 0, 0], [320, 1016, 1016, 832, 960, 960, 0, 768, 0, 0], [832, 1016, 1016, 320, 960, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0101_excludes (r := [976, 1016, 1016, 832, 320, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0089_excludes (r := [976, 1016, 1000, 832, 320, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_002.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_003.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_004.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_005.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_006.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_007.excludes order after

theorem typed_original_dispositions_23_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock23.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock23.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock23.extract 8 16).toList = [[960, 1016, 1016, 832, 320, 960, 0, 768, 0, 0], [320, 960, 1008, 1008, 832, 960, 0, 768, 0, 0], [832, 960, 1008, 1008, 320, 960, 0, 768, 0, 0], [896, 928, 960, 928, 960, 384, 640, 0, 0, 0], [1008, 1008, 976, 992, 448, 576, 0, 0, 0, 0], [1008, 976, 976, 992, 448, 576, 0, 0, 0, 0], [1008, 976, 992, 992, 448, 576, 0, 0, 0, 0], [1008, 976, 992, 736, 448, 576, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_008.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_009.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_010.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_011.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_012.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_013.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_014.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_015.first_cover order) after

theorem typed_original_dispositions_23_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock23.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock23.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock23.extract 16 24).toList = [[1008, 976, 736, 864, 448, 576, 0, 0, 0, 0], [976, 976, 992, 992, 448, 576, 0, 0, 0, 0], [976, 976, 992, 736, 448, 576, 0, 0, 0, 0], [976, 976, 736, 864, 448, 576, 0, 0, 0, 0], [1020, 1020, 0, 0, 896, 896, 896, 0, 0, 0], [896, 1016, 1016, 0, 0, 896, 896, 0, 0, 0], [896, 896, 1008, 1008, 0, 0, 896, 0, 0, 0], [1020, 1020, 0, 0, 896, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_016.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_017.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_018.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_019.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_020.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst023_021.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst023_022.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_023.first_cover order) after

theorem typed_original_dispositions_23_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock23.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock23.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock23.extract 24 32).toList = [[384, 1016, 1016, 0, 0, 896, 896, 0, 0, 0], [896, 1016, 1016, 0, 0, 896, 384, 0, 0, 0], [896, 384, 1008, 1008, 0, 0, 896, 0, 0, 0], [784, 784, 1008, 1008, 0, 0, 0, 768, 0, 0], [784, 784, 1008, 992, 0, 0, 0, 768, 0, 0], [784, 784, 992, 992, 0, 0, 0, 768, 0, 0], [136, 1016, 1016, 0, 0, 896, 896, 0, 0, 0], [136, 1016, 1008, 0, 0, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_024.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_025.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_026.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst023_027.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_028.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_029.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_030.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_031.first_cover order) after

#print axioms typed_original_dispositions_23_000
#print axioms typed_original_dispositions_23_008
#print axioms typed_original_dispositions_23_016
#print axioms typed_original_dispositions_23_024
end FiniteTopology.R865TenTargetReplay
