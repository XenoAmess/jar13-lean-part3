module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1700
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1712
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1628
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1760
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0280
public import FiniteTopologyR865OriginalTenImmediateOrdTwo016
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1276
public import FiniteTopologyR865OriginalTenImmediateOrdTwo017
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0632
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0408
public import FiniteTopologyR865TenOriginalFirstTwoWindow0055
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1540
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1428
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1340
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1492
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1164
public import FiniteTopologyR865TenOriginalFirstTwoWindow0024
public import FiniteTopologyR865TenOriginalFirstTwoWindow0017
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1168
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1236
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1080
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0952
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0616
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0800
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0548
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0320
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0668

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_27_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock27.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock27.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock27.extract 0 8).toList = [[968, 1008, 1016, 832, 960, 960, 0, 768, 0, 0], [968, 1016, 1016, 832, 960, 960, 0, 768, 0, 0], [976, 960, 1008, 1008, 832, 960, 0, 768, 0, 0], [1016, 1016, 1008, 992, 960, 896, 384, 0, 0, 0], [976, 1008, 1008, 1008, 832, 960, 0, 768, 0, 0], [264, 1008, 1016, 0, 768, 768, 768, 768, 0, 0], [264, 1016, 1016, 0, 768, 768, 768, 768, 0, 0], [272, 768, 992, 1008, 0, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_000.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_001.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_002.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_003.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_004.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo016_excludes (r := [264, 1008, 1016, 0, 768, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_006.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo017_excludes (r := [272, 768, 992, 1008, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_27_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock27.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock27.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock27.extract 8 16).toList = [[272, 768, 1008, 1008, 0, 768, 768, 768, 0, 0], [288, 768, 768, 960, 992, 0, 768, 768, 0, 0], [288, 768, 768, 992, 992, 0, 768, 768, 0, 0], [320, 768, 768, 768, 960, 960, 0, 768, 0, 0], [1016, 1016, 1000, 384, 640, 384, 384, 0, 0, 0], [1016, 1016, 936, 384, 640, 384, 384, 0, 0, 0], [1016, 1016, 904, 384, 640, 384, 384, 0, 0, 0], [1016, 952, 1000, 384, 640, 384, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_008.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo017_excludes (r := [288, 768, 768, 960, 992, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_010.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0055_excludes (r := [320, 768, 768, 768, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_012.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_013.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_014.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_015.excludes order after

theorem typed_original_dispositions_27_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock27.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock27.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock27.extract 16 24).toList = [[1016, 952, 968, 384, 640, 384, 384, 0, 0, 0], [1016, 952, 960, 384, 640, 384, 384, 0, 0, 0], [1016, 920, 1000, 384, 640, 384, 384, 0, 0, 0], [1016, 920, 992, 384, 640, 384, 384, 0, 0, 0], [1016, 1000, 912, 384, 640, 384, 384, 0, 0, 0], [384, 1008, 1008, 976, 384, 640, 384, 0, 0, 0], [384, 1008, 1008, 912, 384, 640, 384, 0, 0, 0], [952, 984, 1000, 384, 640, 384, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_016.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_017.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0024_excludes (r := [1016, 920, 1000, 384, 640, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0017_excludes (r := [1016, 920, 992, 384, 640, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_020.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_021.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_022.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0024_excludes (r := [952, 984, 1000, 384, 640, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_27_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock27.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock27.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock27.extract 24 32).toList = [[952, 984, 992, 384, 640, 384, 384, 0, 0, 0], [384, 1008, 944, 976, 384, 640, 384, 0, 0, 0], [384, 1008, 944, 960, 384, 640, 384, 0, 0, 0], [384, 1008, 976, 928, 384, 640, 384, 0, 0, 0], [952, 976, 1000, 384, 640, 384, 384, 0, 0, 0], [384, 384, 992, 992, 928, 384, 640, 0, 0, 0], [384, 384, 992, 928, 960, 384, 640, 0, 0, 0], [384, 944, 992, 976, 384, 640, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0017_excludes (r := [952, 984, 992, 384, 640, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_025.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_026.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_027.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_028.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_029.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_030.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_031.excludes order after

#print axioms typed_original_dispositions_27_000
#print axioms typed_original_dispositions_27_008
#print axioms typed_original_dispositions_27_016
#print axioms typed_original_dispositions_27_024
end FiniteTopology.R865TenTargetReplay
