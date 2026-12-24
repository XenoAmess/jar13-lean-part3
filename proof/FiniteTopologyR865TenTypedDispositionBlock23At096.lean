module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0068
public import FiniteTopologyR865OriginalTenGeometricDonors1216
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0048
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0128
public import FiniteTopologyR865TenOriginalFirstTwoWindow0099
public import FiniteTopologyR865OriginalTenGeometricDonors0788
public import FiniteTopologyR865OriginalTenGeometricDonors0880
public import FiniteTopologyR865OriginalTenGeometricDonors0924
public import FiniteTopologyR865OriginalTenGeometricDonors0632
public import FiniteTopologyR865OriginalTenGeometricDonors0540
public import FiniteTopologyR865OriginalTenGeometricDonors0288
public import FiniteTopologyR865OriginalTenGeometricDonors0236
public import FiniteTopologyR865OriginalTenGeometricDonors1132
public import FiniteTopologyR865OriginalTenGeometricDonors0744
public import FiniteTopologyR865OriginalTenGeometricDonors0176
public import FiniteTopologyR865OriginalTenGeometricDonors0460
public import FiniteTopologyR865OriginalTenGeometricDonors0292
public import FiniteTopologyR865OriginalTenGeometricDonors0012
public import FiniteTopologyR865TenOriginalFirstTwoWindow0095
public import FiniteTopologyR865TenOriginalFirstTwoWindow0038
public import FiniteTopologyR865OriginalTenGeometricDonors0708
public import FiniteTopologyR865TenOriginalFirstTwoWindow0003
public import FiniteTopologyR865OriginalTenGeometricDonors0376
public import FiniteTopologyR865TenOriginalFirstTwoWindow0127
public import FiniteTopologyR865OriginalTenGeometricDonors0080
public import FiniteTopologyR865OriginalTenGeometricDonors0028
public import FiniteTopologyR865TenOriginalFirstTwoWindow0063

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_23_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock23.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock23.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock23.extract 96 104).toList = [[304, 560, 960, 960, 0, 0, 0, 768, 0, 0], [400, 544, 1008, 1008, 0, 0, 896, 0, 0, 0], [400, 544, 1008, 976, 0, 0, 896, 0, 0, 0], [400, 544, 1008, 992, 0, 0, 896, 0, 0, 0], [400, 544, 976, 992, 0, 0, 896, 0, 0, 0], [1008, 984, 1000, 0, 448, 704, 0, 0, 0, 0], [1016, 984, 1000, 0, 448, 704, 0, 0, 0, 0], [1016, 984, 992, 0, 448, 704, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_096.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_097.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_098.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_099.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0099_excludes (r := [400, 544, 976, 992, 0, 0, 896, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_101.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_102.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_103.first_cover order) after

theorem typed_original_dispositions_23_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock23.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock23.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock23.extract 104 112).toList = [[776, 1016, 1016, 0, 0, 0, 768, 768, 0, 0], [776, 1016, 1008, 0, 0, 0, 768, 768, 0, 0], [784, 768, 1008, 1008, 0, 0, 0, 768, 0, 0], [784, 768, 1008, 992, 0, 0, 0, 768, 0, 0], [1020, 1020, 0, 0, 896, 384, 640, 0, 0, 0], [640, 1016, 1016, 0, 0, 896, 384, 0, 0, 0], [384, 640, 1008, 1008, 0, 0, 896, 0, 0, 0], [896, 1016, 1016, 0, 0, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_104.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_105.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_106.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_107.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_108.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_109.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_110.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_111.first_cover order) after

theorem typed_original_dispositions_23_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock23.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock23.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock23.extract 112 120).toList = [[784, 272, 1008, 1008, 0, 0, 0, 768, 0, 0], [784, 272, 1008, 992, 0, 0, 0, 768, 0, 0], [784, 272, 992, 992, 0, 0, 0, 768, 0, 0], [784, 288, 1008, 1008, 0, 0, 0, 768, 0, 0], [784, 288, 1008, 976, 0, 0, 0, 768, 0, 0], [784, 288, 1008, 992, 0, 0, 0, 768, 0, 0], [784, 288, 1008, 960, 0, 0, 0, 768, 0, 0], [784, 288, 976, 992, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_112.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_113.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_114.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_115.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_116.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_117.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0095_excludes (r := [784, 288, 1008, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0038_excludes (r := [784, 288, 976, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_23_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock23.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock23.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock23.extract 120 128).toList = [[520, 1016, 1016, 0, 0, 896, 384, 0, 0, 0], [520, 1016, 1008, 0, 0, 896, 384, 0, 0, 0], [384, 528, 1008, 1008, 0, 0, 896, 0, 0, 0], [384, 528, 1008, 992, 0, 0, 896, 0, 0, 0], [784, 48, 1008, 1008, 0, 0, 0, 768, 0, 0], [784, 48, 1008, 976, 0, 0, 0, 768, 0, 0], [784, 48, 1008, 992, 0, 0, 0, 768, 0, 0], [784, 48, 1008, 960, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_120.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0003_excludes (r := [520, 1016, 1008, 0, 0, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_122.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0127_excludes (r := [384, 528, 1008, 992, 0, 0, 896, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_124.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_125.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_126.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0063_excludes (r := [784, 48, 1008, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_23_096
#print axioms typed_original_dispositions_23_104
#print axioms typed_original_dispositions_23_112
#print axioms typed_original_dispositions_23_120
end FiniteTopology.R865TenTargetReplay
