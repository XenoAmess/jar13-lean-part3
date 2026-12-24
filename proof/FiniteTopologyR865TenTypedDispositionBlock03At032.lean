module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1744
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0324
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1688
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1248
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1052
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1252
public import FiniteTopologyR865OriginalTenImmediateOrdTwo002
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0568
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1640
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1608
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1584
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0284
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0028
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1664
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1524
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0356
public import FiniteTopologyR865TenOriginalFirstTwoWindow0100
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0984
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0648
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1304
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0972
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0748
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0896
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0380
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1720
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0044
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1604
public import FiniteTopologyR865OriginalTenGeometricDonors1632

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_03_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock03.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock03.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock03.extract 32 40).toList = [[768, 1016, 1016, 992, 992, 0, 768, 768, 0, 0], [1020, 1020, 768, 992, 992, 0, 768, 768, 0, 0], [992, 1016, 1016, 768, 992, 0, 768, 768, 0, 0], [880, 944, 880, 944, 0, 768, 768, 768, 0, 0], [880, 944, 880, 912, 0, 768, 768, 768, 0, 0], [880, 944, 976, 880, 0, 768, 768, 768, 0, 0], [880, 944, 976, 816, 0, 768, 768, 768, 0, 0], [880, 944, 848, 912, 0, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_032.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_033.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_034.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_035.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_036.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_037.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_038.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo002_excludes (r := [880, 944, 848, 912, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_03_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock03.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock03.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock03.extract 40 48).toList = [[768, 992, 864, 928, 864, 0, 768, 768, 0, 0], [968, 1016, 1016, 768, 768, 960, 0, 768, 0, 0], [968, 1016, 1008, 768, 768, 960, 0, 768, 0, 0], [768, 976, 1008, 1008, 768, 960, 0, 768, 0, 0], [768, 768, 960, 960, 960, 960, 0, 768, 0, 0], [768, 768, 1008, 1008, 960, 960, 0, 768, 0, 0], [1020, 1020, 768, 768, 960, 960, 0, 768, 0, 0], [768, 1016, 1016, 768, 960, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_040.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_041.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_042.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_043.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_044.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_045.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_046.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_047.excludes order after

theorem typed_original_dispositions_03_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock03.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock03.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock03.extract 48 56).toList = [[960, 1016, 1016, 768, 768, 960, 0, 768, 0, 0], [768, 960, 1008, 1008, 768, 960, 0, 768, 0, 0], [768, 864, 928, 864, 928, 0, 768, 768, 0, 0], [992, 992, 992, 992, 992, 896, 896, 0, 0, 0], [1020, 1020, 992, 992, 992, 896, 896, 0, 0, 0], [992, 1016, 1016, 992, 992, 896, 896, 0, 0, 0], [1016, 1016, 1016, 992, 992, 896, 896, 0, 0, 0], [992, 992, 992, 928, 960, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_048.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_049.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_050.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0100_excludes (r := [992, 992, 992, 992, 992, 896, 896, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_052.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_053.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_054.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_055.excludes order after

theorem typed_original_dispositions_03_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock03.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock03.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock03.extract 56 64).toList = [[992, 992, 928, 960, 928, 384, 640, 0, 0, 0], [992, 928, 960, 928, 928, 384, 640, 0, 0, 0], [992, 928, 960, 928, 960, 384, 640, 0, 0, 0], [1020, 1020, 992, 928, 960, 384, 640, 0, 0, 0], [960, 1016, 1016, 992, 928, 384, 640, 0, 0, 0], [992, 1016, 1016, 928, 960, 384, 640, 0, 0, 0], [976, 848, 1008, 1008, 320, 960, 0, 768, 0, 0], [1020, 1020, 0, 896, 896, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_056.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_057.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_058.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_059.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_060.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_061.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_062.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_063.first_cover order) after

#print axioms typed_original_dispositions_03_032
#print axioms typed_original_dispositions_03_040
#print axioms typed_original_dispositions_03_048
#print axioms typed_original_dispositions_03_056
end FiniteTopology.R865TenTargetReplay
