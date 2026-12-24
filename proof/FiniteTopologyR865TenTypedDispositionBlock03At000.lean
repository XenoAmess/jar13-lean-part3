module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1724
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1660
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1648
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1148
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0936
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1108
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1220
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0884
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0704
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0788
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1692
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1668
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1116
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1184
public import FiniteTopologyR865TenOriginalFirstTwoWindow0009
public import FiniteTopologyR865TenOriginalFirstTwoWindow0010
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1120
public import FiniteTopologyR865OriginalTenImmediateOrdTwo002
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1012
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1020
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0596
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1248
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1052
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0912
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0824

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_03_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock03.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock03.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock03.extract 0 8).toList = [[768, 1016, 1016, 0, 960, 960, 768, 768, 0, 0], [960, 1016, 1016, 0, 768, 960, 768, 768, 0, 0], [768, 960, 1008, 1008, 0, 960, 768, 768, 0, 0], [768, 960, 992, 992, 992, 0, 768, 768, 0, 0], [768, 960, 992, 992, 864, 0, 768, 768, 0, 0], [864, 880, 944, 944, 0, 768, 768, 768, 0, 0], [864, 880, 944, 976, 0, 768, 768, 768, 0, 0], [864, 880, 944, 912, 0, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_000.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_001.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_002.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_003.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_004.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_005.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_006.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_007.excludes order after

theorem typed_original_dispositions_03_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock03.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock03.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock03.extract 8 16).toList = [[768, 960, 992, 864, 864, 0, 768, 768, 0, 0], [768, 960, 992, 864, 928, 0, 768, 768, 0, 0], [864, 880, 912, 912, 0, 768, 768, 768, 0, 0], [968, 1008, 1016, 0, 768, 960, 768, 768, 0, 0], [968, 1016, 1016, 0, 768, 960, 768, 768, 0, 0], [768, 976, 1008, 1008, 0, 960, 768, 768, 0, 0], [864, 928, 880, 944, 0, 768, 768, 768, 0, 0], [864, 928, 880, 976, 0, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_008.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_009.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_010.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_011.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_012.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_013.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_014.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_015.excludes order after

theorem typed_original_dispositions_03_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock03.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock03.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock03.extract 16 24).toList = [[864, 928, 880, 912, 0, 768, 768, 768, 0, 0], [864, 928, 976, 816, 0, 768, 768, 768, 0, 0], [864, 928, 976, 976, 0, 768, 768, 768, 0, 0], [864, 928, 976, 848, 0, 768, 768, 768, 0, 0], [864, 928, 848, 912, 0, 768, 768, 768, 0, 0], [864, 944, 944, 848, 0, 768, 768, 768, 0, 0], [864, 944, 976, 944, 0, 768, 768, 768, 0, 0], [864, 944, 976, 816, 0, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0009_excludes (r := [864, 928, 880, 912, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0010_excludes (r := [864, 928, 976, 816, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_018.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0010_excludes (r := [864, 928, 976, 848, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo002_excludes (r := [864, 928, 848, 912, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_021.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_022.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_023.excludes order after

theorem typed_original_dispositions_03_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock03.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock03.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock03.extract 24 32).toList = [[864, 944, 976, 912, 0, 768, 768, 768, 0, 0], [864, 944, 848, 912, 0, 768, 768, 768, 0, 0], [768, 960, 864, 928, 864, 0, 768, 768, 0, 0], [768, 992, 992, 992, 992, 0, 768, 768, 0, 0], [768, 992, 992, 992, 864, 0, 768, 768, 0, 0], [768, 992, 992, 864, 864, 0, 768, 768, 0, 0], [768, 992, 992, 864, 928, 0, 768, 768, 0, 0], [880, 880, 912, 912, 0, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_024.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo002_excludes (r := [864, 944, 848, 912, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_026.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_027.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_028.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_029.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_030.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_031.excludes order after

#print axioms typed_original_dispositions_03_000
#print axioms typed_original_dispositions_03_008
#print axioms typed_original_dispositions_03_016
#print axioms typed_original_dispositions_03_024
end FiniteTopology.R865TenTargetReplay
