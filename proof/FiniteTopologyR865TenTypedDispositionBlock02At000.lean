module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0596
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0528
public import FiniteTopologyR865OriginalTenGeometricDonors0916
public import FiniteTopologyR865OriginalTenGeometricDonors0844
public import FiniteTopologyR865OriginalTenGeometricDonors0984
public import FiniteTopologyR865OriginalTenGeometricDonors1492
public import FiniteTopologyR865OriginalTenGeometricDonors0680
public import FiniteTopologyR865OriginalTenGeometricDonors0596
public import FiniteTopologyR865OriginalTenGeometricDonors0684
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0468
public import FiniteTopologyR865OriginalTenGeometricDonors0340
public import FiniteTopologyR865OriginalTenGeometricDonors1312
public import FiniteTopologyR865OriginalTenGeometricDonors0424
public import FiniteTopologyR865OriginalTenGeometricDonors0344
public import FiniteTopologyR865OriginalTenGeometricDonors0508
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0384
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0124
public import FiniteTopologyR865TenOriginalFirstTwoWindow0123
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1560
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1516
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1432
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1436
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1280

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_02_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock02.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock02.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock02.extract 0 8).toList = [[992, 944, 960, 432, 0, 384, 640, 0, 0, 0], [992, 944, 960, 720, 0, 384, 640, 0, 0, 0], [1008, 1008, 944, 976, 0, 384, 640, 0, 0, 0], [1008, 1008, 944, 960, 0, 384, 640, 0, 0, 0], [1008, 1008, 928, 960, 0, 384, 640, 0, 0, 0], [1008, 944, 944, 960, 0, 384, 640, 0, 0, 0], [1008, 944, 976, 944, 0, 384, 640, 0, 0, 0], [1008, 944, 976, 928, 0, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_000.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_001.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric002_002.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric002_003.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric002_004.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric002_005.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric002_006.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric002_007.first_cover order) after

theorem typed_original_dispositions_02_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock02.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock02.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock02.extract 8 16).toList = [[1008, 944, 976, 432, 0, 384, 640, 0, 0, 0], [1008, 944, 960, 928, 0, 384, 640, 0, 0, 0], [1008, 944, 960, 432, 0, 384, 640, 0, 0, 0], [1008, 944, 960, 960, 0, 384, 640, 0, 0, 0], [1008, 944, 960, 720, 0, 384, 640, 0, 0, 0], [1008, 928, 960, 432, 0, 384, 640, 0, 0, 0], [944, 944, 960, 960, 0, 384, 640, 0, 0, 0], [944, 944, 960, 720, 0, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric002_008.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric002_009.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric002_010.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric002_011.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric002_012.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_013.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric002_014.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric002_015.first_cover order) after

theorem typed_original_dispositions_02_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock02.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock02.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock02.extract 16 24).toList = [[944, 976, 944, 976, 0, 384, 640, 0, 0, 0], [944, 976, 944, 960, 0, 384, 640, 0, 0, 0], [944, 976, 944, 720, 0, 384, 640, 0, 0, 0], [944, 976, 928, 960, 0, 384, 640, 0, 0, 0], [944, 976, 928, 720, 0, 384, 640, 0, 0, 0], [944, 976, 432, 720, 0, 384, 640, 0, 0, 0], [944, 960, 928, 720, 0, 384, 640, 0, 0, 0], [944, 960, 432, 720, 0, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric002_016.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric002_017.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric002_018.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric002_019.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric002_020.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric002_021.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_022.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric002_023.first_cover order) after

theorem typed_original_dispositions_02_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock02.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock02.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock02.extract 24 32).toList = [[944, 960, 960, 432, 0, 384, 640, 0, 0, 0], [928, 960, 432, 720, 0, 384, 640, 0, 0, 0], [992, 992, 1008, 1008, 0, 768, 768, 768, 0, 0], [992, 992, 1008, 880, 0, 768, 768, 768, 0, 0], [992, 992, 1008, 816, 0, 768, 768, 768, 0, 0], [992, 992, 880, 880, 0, 768, 768, 768, 0, 0], [992, 992, 880, 944, 0, 768, 768, 768, 0, 0], [992, 992, 880, 816, 0, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_024.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0123_excludes (r := [928, 960, 432, 720, 0, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_026.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_027.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_028.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_029.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_030.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_031.excludes order after

#print axioms typed_original_dispositions_02_000
#print axioms typed_original_dispositions_02_008
#print axioms typed_original_dispositions_02_016
#print axioms typed_original_dispositions_02_024
end FiniteTopology.R865TenTargetReplay
