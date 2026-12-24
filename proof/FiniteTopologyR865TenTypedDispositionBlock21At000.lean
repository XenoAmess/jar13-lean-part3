module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0396
public import FiniteTopologyR865TenOriginalFirstTwoWindow0077
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0400
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1620
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1600
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1560
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1568
public import FiniteTopologyR865TenOriginalFirstTwoWindow0036
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1492
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1564
public import FiniteTopologyR865TenOriginalFirstTwoWindow0029
public import FiniteTopologyR865OriginalTenImmediateOrdTwo013
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1504
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1444
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1384
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1236
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1300
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1108
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0720
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1368

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_21_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock21.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock21.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock21.extract 0 8).toList = [[800, 288, 544, 992, 992, 0, 768, 768, 0, 0], [832, 320, 576, 768, 960, 960, 0, 768, 0, 0], [896, 384, 384, 992, 992, 640, 768, 0, 0, 0], [832, 320, 576, 320, 960, 960, 0, 768, 0, 0], [1016, 1016, 1016, 896, 384, 640, 768, 0, 0, 0], [1016, 1016, 952, 896, 384, 640, 768, 0, 0, 0], [1016, 1016, 920, 896, 384, 640, 768, 0, 0, 0], [1016, 1016, 1008, 896, 384, 640, 768, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_000.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0077_excludes (r := [832, 320, 576, 768, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_002.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0077_excludes (r := [832, 320, 576, 320, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_004.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_005.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_006.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_007.excludes order after

theorem typed_original_dispositions_21_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock21.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock21.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock21.extract 8 16).toList = [[1016, 1016, 944, 896, 384, 640, 768, 0, 0, 0], [1016, 1016, 912, 896, 384, 640, 768, 0, 0, 0], [1016, 952, 984, 896, 384, 640, 768, 0, 0, 0], [1016, 952, 968, 896, 384, 640, 768, 0, 0, 0], [1016, 952, 1008, 896, 384, 640, 768, 0, 0, 0], [1016, 952, 976, 896, 384, 640, 768, 0, 0, 0], [1016, 952, 960, 896, 384, 640, 768, 0, 0, 0], [1016, 920, 1008, 896, 384, 640, 768, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0036_excludes (r := [1016, 1016, 944, 896, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_009.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_010.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0029_excludes (r := [1016, 952, 968, 896, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo013_excludes (r := [1016, 952, 1008, 896, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo013_excludes (r := [1016, 952, 976, 896, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo013_excludes (r := [1016, 952, 960, 896, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo013_excludes (r := [1016, 920, 1008, 896, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_21_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock21.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock21.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock21.extract 16 24).toList = [[1016, 920, 992, 896, 384, 640, 768, 0, 0, 0], [768, 1008, 1008, 1008, 896, 384, 640, 0, 0, 0], [768, 1008, 1008, 944, 896, 384, 640, 0, 0, 0], [768, 1008, 1008, 992, 896, 384, 640, 0, 0, 0], [768, 1008, 1008, 928, 896, 384, 640, 0, 0, 0], [952, 984, 1000, 896, 384, 640, 768, 0, 0, 0], [952, 984, 1008, 896, 384, 640, 768, 0, 0, 0], [952, 984, 992, 896, 384, 640, 768, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo013_excludes (r := [1016, 920, 992, 896, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_017.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_018.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_019.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_020.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_021.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo013_excludes (r := [952, 984, 1008, 896, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo013_excludes (r := [952, 984, 992, 896, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_21_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock21.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock21.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock21.extract 24 32).toList = [[768, 1008, 944, 976, 896, 384, 640, 0, 0, 0], [768, 1008, 944, 992, 896, 384, 640, 0, 0, 0], [768, 1008, 944, 960, 896, 384, 640, 0, 0, 0], [952, 968, 1008, 896, 384, 640, 768, 0, 0, 0], [640, 768, 992, 992, 992, 896, 384, 0, 0, 0], [640, 768, 992, 992, 960, 896, 384, 0, 0, 0], [768, 944, 976, 992, 896, 384, 640, 0, 0, 0], [896, 1008, 1008, 1008, 384, 640, 768, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_024.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo013_excludes (r := [768, 1008, 944, 992, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo013_excludes (r := [768, 1008, 944, 960, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo013_excludes (r := [952, 968, 1008, 896, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_028.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_029.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo013_excludes (r := [768, 944, 976, 992, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_031.excludes order after

#print axioms typed_original_dispositions_21_000
#print axioms typed_original_dispositions_21_008
#print axioms typed_original_dispositions_21_016
#print axioms typed_original_dispositions_21_024
end FiniteTopology.R865TenTargetReplay
