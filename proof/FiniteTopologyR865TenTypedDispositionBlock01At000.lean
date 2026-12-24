module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenImmediateOrdTwo001
public import FiniteTopologyR865OriginalTenGeometricDonors0840
public import FiniteTopologyR865OriginalTenGeometricDonors0504
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0192
public import FiniteTopologyR865OriginalTenGeometricDonors0916
public import FiniteTopologyR865OriginalTenGeometricDonors0508
public import FiniteTopologyR865OriginalTenGeometricDonors0664
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0244
public import FiniteTopologyR865TenOriginalFirstTwoWindow0016
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0492
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0676
public import FiniteTopologyR865OriginalTenGeometricDonors0572
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0272
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0172
public import FiniteTopologyR865OriginalTenGeometricDonors0248
public import FiniteTopologyR865TenOriginalFirstTwoWindow0124
public import FiniteTopologyR865TenOriginalFirstTwoWindow0023
public import FiniteTopologyR865TenOriginalFirstTwoWindow0079
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1376
public import FiniteTopologyR865TenOriginalFirstTwoWindow0019
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1076
public import FiniteTopologyR865TenOriginalFirstTwoWindow0011
public import FiniteTopologyR865TenOriginalFirstTwoWindow0008
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1400
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1192

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_01_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock01.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock01.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock01.extract 0 8).toList = [[288, 544, 96, 960, 960, 0, 0, 768, 0, 0], [1016, 984, 992, 192, 320, 576, 0, 0, 0, 0], [144, 992, 944, 976, 0, 384, 640, 0, 0, 0], [144, 992, 944, 960, 0, 384, 640, 0, 0, 0], [984, 1000, 1008, 192, 320, 576, 0, 0, 0, 0], [144, 1008, 944, 976, 0, 384, 640, 0, 0, 0], [144, 1008, 944, 960, 0, 384, 640, 0, 0, 0], [144, 1008, 928, 960, 0, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo001_excludes (r := [288, 544, 96, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric001_001.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric001_002.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_003.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric001_004.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric001_005.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric001_006.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_007.excludes order after

theorem typed_original_dispositions_01_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock01.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock01.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock01.extract 8 16).toList = [[1020, 1020, 0, 384, 640, 768, 384, 0, 0, 0], [384, 1016, 1016, 0, 384, 640, 768, 0, 0, 0], [768, 1016, 1016, 0, 384, 640, 384, 0, 0, 0], [768, 384, 1008, 1008, 0, 384, 640, 0, 0, 0], [272, 528, 1008, 1008, 0, 0, 768, 768, 0, 0], [272, 528, 1008, 992, 0, 0, 768, 768, 0, 0], [272, 528, 992, 992, 0, 0, 768, 768, 0, 0], [288, 544, 768, 992, 992, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0016_excludes (r := [1020, 1020, 0, 384, 640, 768, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_009.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_010.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_011.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric001_012.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_013.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_014.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric001_015.first_cover order) after

theorem typed_original_dispositions_01_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock01.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock01.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock01.extract 16 24).toList = [[288, 544, 768, 992, 960, 0, 0, 768, 0, 0], [288, 544, 768, 960, 960, 0, 0, 768, 0, 0], [384, 384, 1008, 1008, 0, 640, 768, 0, 0, 0], [288, 544, 288, 992, 992, 0, 0, 768, 0, 0], [288, 544, 288, 992, 960, 0, 0, 768, 0, 0], [288, 544, 288, 960, 960, 0, 0, 768, 0, 0], [1008, 1016, 1016, 0, 384, 640, 768, 0, 0, 0], [1008, 1016, 952, 0, 384, 640, 768, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0124_excludes (r := [288, 544, 768, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0023_excludes (r := [288, 544, 768, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_018.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0079_excludes (r := [288, 544, 288, 992, 992, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo001_excludes (r := [288, 544, 288, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo001_excludes (r := [288, 544, 288, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_022.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0019_excludes (r := [1008, 1016, 952, 0, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_01_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock01.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock01.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock01.extract 24 32).toList = [[1008, 1016, 920, 0, 384, 640, 768, 0, 0, 0], [1008, 1016, 408, 0, 384, 640, 768, 0, 0, 0], [1008, 952, 984, 0, 384, 640, 768, 0, 0, 0], [1008, 952, 968, 0, 384, 640, 768, 0, 0, 0], [1008, 952, 840, 0, 384, 640, 768, 0, 0, 0], [1016, 1016, 1016, 0, 384, 640, 768, 0, 0, 0], [1016, 1016, 944, 0, 384, 640, 768, 0, 0, 0], [1016, 1016, 952, 0, 384, 640, 768, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_024.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo001_excludes (r := [1008, 1016, 408, 0, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0011_excludes (r := [1008, 952, 984, 0, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0008_excludes (r := [1008, 952, 968, 0, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo001_excludes (r := [1008, 952, 840, 0, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_029.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0019_excludes (r := [1016, 1016, 944, 0, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_031.excludes order after

#print axioms typed_original_dispositions_01_000
#print axioms typed_original_dispositions_01_008
#print axioms typed_original_dispositions_01_016
#print axioms typed_original_dispositions_01_024
end FiniteTopology.R865TenTargetReplay
