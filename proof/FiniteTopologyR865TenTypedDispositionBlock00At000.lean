module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0664
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1716
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0244
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1656
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1700
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1604
public import FiniteTopologyR865OriginalTenGeometricDonors1744
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1752
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0132
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0040
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1728
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0084
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1688
public import FiniteTopologyR865OriginalTenGeometricDonors1252
public import FiniteTopologyR865TenOriginalFirstTwoWindow0005
public import FiniteTopologyR865OriginalTenGeometricDonors0592
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0056
public import FiniteTopologyR865OriginalTenGeometricDonors0028
public import FiniteTopologyR865TenOriginalFirstTwoWindow0057
public import FiniteTopologyR865TenOriginalFirstTwoWindow0015
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0620
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0188
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0208
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0068
public import FiniteTopologyR865OriginalTenGeometricDonors0124
public import FiniteTopologyR865TenOriginalFirstTwoWindow0097
public import FiniteTopologyR865TenOriginalFirstTwoWindow0064
public import FiniteTopologyR865OriginalTenGeometricDonors1300
public import FiniteTopologyR865OriginalTenGeometricDonors1232

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_00_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock00.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock00.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock00.extract 0 8).toList = [[832, 960, 960, 960, 960, 960, 0, 768, 0, 0], [832, 1016, 1016, 960, 960, 960, 0, 768, 0, 0], [1020, 1020, 832, 960, 960, 960, 0, 768, 0, 0], [832, 960, 1008, 1008, 960, 960, 0, 768, 0, 0], [960, 1016, 1016, 832, 960, 960, 0, 768, 0, 0], [960, 960, 1008, 1008, 832, 960, 0, 768, 0, 0], [832, 1008, 1008, 1008, 960, 960, 0, 768, 0, 0], [1008, 1016, 1016, 832, 960, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_000.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_001.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_002.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_003.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_004.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_005.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_006.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_007.excludes order after

theorem typed_original_dispositions_00_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock00.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock00.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock00.extract 8 16).toList = [[1008, 1016, 984, 832, 960, 960, 0, 768, 0, 0], [1008, 984, 1000, 832, 960, 960, 0, 768, 0, 0], [1016, 1016, 1016, 832, 960, 960, 0, 768, 0, 0], [1016, 1016, 984, 832, 960, 960, 0, 768, 0, 0], [1016, 984, 1000, 832, 960, 960, 0, 768, 0, 0], [960, 1008, 1008, 1008, 832, 960, 0, 768, 0, 0], [264, 1016, 1016, 0, 0, 768, 768, 768, 0, 0], [264, 1016, 1008, 0, 0, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_008.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_009.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_010.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_011.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_012.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_013.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_014.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0005_excludes (r := [264, 1016, 1008, 0, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_00_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock00.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock00.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock00.extract 16 24).toList = [[272, 768, 1008, 1008, 0, 0, 768, 768, 0, 0], [272, 768, 1008, 992, 0, 0, 768, 768, 0, 0], [288, 768, 768, 992, 992, 0, 0, 768, 0, 0], [288, 768, 768, 992, 960, 0, 0, 768, 0, 0], [1020, 1020, 0, 384, 640, 384, 640, 0, 0, 0], [640, 1016, 1016, 0, 384, 640, 384, 0, 0, 0], [384, 640, 1008, 1008, 0, 384, 640, 0, 0, 0], [272, 272, 1008, 1008, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_016.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_017.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_018.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0057_excludes (r := [288, 768, 768, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0015_excludes (r := [1020, 1020, 0, 384, 640, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_021.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_022.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_023.first_cover order) after

theorem typed_original_dispositions_00_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock00.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock00.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock00.extract 24 32).toList = [[272, 272, 1008, 992, 0, 0, 768, 768, 0, 0], [272, 272, 992, 992, 0, 0, 768, 768, 0, 0], [288, 768, 288, 992, 992, 0, 0, 768, 0, 0], [288, 768, 288, 992, 960, 0, 0, 768, 0, 0], [288, 768, 288, 960, 960, 0, 0, 768, 0, 0], [1008, 1016, 984, 0, 384, 640, 384, 0, 0, 0], [1008, 1016, 920, 0, 384, 640, 384, 0, 0, 0], [1008, 952, 984, 0, 384, 640, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_024.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_025.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_026.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0097_excludes (r := [288, 768, 288, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0064_excludes (r := [288, 768, 288, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_029.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_030.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_031.first_cover order) after

#print axioms typed_original_dispositions_00_000
#print axioms typed_original_dispositions_00_008
#print axioms typed_original_dispositions_00_016
#print axioms typed_original_dispositions_00_024
end FiniteTopology.R865TenTargetReplay
