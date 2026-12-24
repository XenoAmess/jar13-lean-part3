module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenImmediateOrdTwo020
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1192
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1044
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0748
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0636
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1728
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1636
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1176
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1036
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0880
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0732
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0804
public import FiniteTopologyR865TenOriginalFirstTwoWindow0118
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1648
public import FiniteTopologyR865OriginalTenImmediateOrdTwo021
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1264
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1068
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0856
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0784
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1748
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0328
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1684

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_31_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock31.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock31.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock31.extract 0 8).toList = [[288, 960, 960, 960, 992, 0, 768, 768, 0, 0], [288, 960, 960, 960, 864, 0, 768, 768, 0, 0], [288, 960, 960, 992, 992, 0, 768, 768, 0, 0], [288, 960, 960, 992, 864, 0, 768, 768, 0, 0], [288, 960, 960, 864, 864, 0, 768, 768, 0, 0], [288, 960, 960, 864, 928, 0, 768, 768, 0, 0], [264, 1008, 1016, 0, 960, 960, 768, 768, 0, 0], [264, 1016, 1016, 0, 960, 960, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo020_excludes (r := [288, 960, 960, 960, 992, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo020_excludes (r := [288, 960, 960, 960, 864, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_002.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_003.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_004.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_005.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo020_excludes (r := [264, 1008, 1016, 0, 960, 960, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_007.excludes order after

theorem typed_original_dispositions_31_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock31.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock31.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock31.extract 8 16).toList = [[272, 960, 1008, 1008, 0, 960, 768, 768, 0, 0], [288, 960, 992, 992, 992, 0, 768, 768, 0, 0], [288, 960, 992, 992, 864, 0, 768, 768, 0, 0], [288, 960, 992, 864, 864, 0, 768, 768, 0, 0], [288, 960, 992, 864, 928, 0, 768, 768, 0, 0], [464, 976, 928, 928, 384, 640, 384, 0, 0, 0], [288, 1016, 1016, 960, 992, 0, 768, 768, 0, 0], [1020, 1020, 288, 960, 992, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_008.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_009.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_010.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_011.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_012.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_013.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo020_excludes (r := [288, 1016, 1016, 960, 992, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo020_excludes (r := [1020, 1020, 288, 960, 992, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_31_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock31.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock31.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock31.extract 16 24).toList = [[992, 1016, 1016, 288, 960, 0, 768, 768, 0, 0], [272, 976, 1008, 1008, 0, 960, 768, 768, 0, 0], [960, 1016, 1016, 288, 992, 0, 768, 768, 0, 0], [288, 960, 864, 928, 864, 0, 768, 768, 0, 0], [912, 1016, 1016, 320, 768, 960, 0, 768, 0, 0], [912, 1016, 1000, 320, 768, 960, 0, 768, 0, 0], [320, 912, 1008, 1008, 768, 960, 0, 768, 0, 0], [288, 992, 992, 992, 992, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0118_excludes (r := [992, 1016, 1016, 288, 960, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_017.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo020_excludes (r := [960, 1016, 1016, 288, 992, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo020_excludes (r := [288, 960, 864, 928, 864, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo020_excludes (r := [912, 1016, 1016, 320, 768, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo020_excludes (r := [912, 1016, 1000, 320, 768, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo021_excludes (r := [320, 912, 1008, 1008, 768, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_023.excludes order after

theorem typed_original_dispositions_31_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock31.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock31.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock31.extract 24 32).toList = [[288, 992, 992, 992, 864, 0, 768, 768, 0, 0], [288, 992, 992, 864, 864, 0, 768, 768, 0, 0], [288, 992, 992, 864, 928, 0, 768, 768, 0, 0], [976, 976, 928, 928, 384, 640, 384, 0, 0, 0], [288, 1016, 1016, 992, 992, 0, 768, 768, 0, 0], [1020, 1020, 288, 992, 992, 0, 768, 768, 0, 0], [992, 1016, 1016, 288, 992, 0, 768, 768, 0, 0], [288, 992, 864, 928, 864, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_024.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_025.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_026.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_027.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_028.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_029.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_030.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo021_excludes (r := [288, 992, 864, 928, 864, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_31_000
#print axioms typed_original_dispositions_31_008
#print axioms typed_original_dispositions_31_016
#print axioms typed_original_dispositions_31_024
end FiniteTopology.R865TenTargetReplay
