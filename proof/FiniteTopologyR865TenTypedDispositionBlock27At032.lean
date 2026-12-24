module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenImmediateOrdTwo017
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1360
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1188
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0980
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0928
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0688
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1384
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1236
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1032
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0768
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0800
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0460
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0748
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0268
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0880
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0480
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0724
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0400
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0076

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_27_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock27.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock27.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock27.extract 32 40).toList = [[272, 992, 992, 1008, 0, 768, 768, 768, 0, 0], [272, 992, 992, 880, 0, 768, 768, 768, 0, 0], [272, 992, 992, 816, 0, 768, 768, 768, 0, 0], [272, 992, 1008, 1008, 0, 768, 768, 768, 0, 0], [272, 992, 1008, 864, 0, 768, 768, 768, 0, 0], [272, 992, 1008, 880, 0, 768, 768, 768, 0, 0], [272, 992, 1008, 816, 0, 768, 768, 768, 0, 0], [272, 992, 864, 944, 0, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo017_excludes (r := [272, 992, 992, 1008, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo017_excludes (r := [272, 992, 992, 880, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo017_excludes (r := [272, 992, 992, 816, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_035.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo017_excludes (r := [272, 992, 1008, 864, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_037.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_038.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo017_excludes (r := [272, 992, 864, 944, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_27_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock27.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock27.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock27.extract 40 48).toList = [[272, 992, 864, 912, 0, 768, 768, 768, 0, 0], [272, 992, 880, 944, 0, 768, 768, 768, 0, 0], [272, 992, 880, 912, 0, 768, 768, 768, 0, 0], [272, 1008, 1008, 1008, 0, 768, 768, 768, 0, 0], [272, 1008, 1008, 864, 0, 768, 768, 768, 0, 0], [272, 1008, 1008, 880, 0, 768, 768, 768, 0, 0], [272, 1008, 1008, 816, 0, 768, 768, 768, 0, 0], [272, 1008, 864, 928, 0, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo017_excludes (r := [272, 992, 864, 912, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_041.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_042.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_043.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_044.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_045.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_046.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo017_excludes (r := [272, 1008, 864, 928, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_27_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock27.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock27.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock27.extract 48 56).toList = [[272, 1008, 864, 944, 0, 768, 768, 768, 0, 0], [272, 1008, 864, 912, 0, 768, 768, 768, 0, 0], [272, 1008, 880, 944, 0, 768, 768, 768, 0, 0], [272, 1008, 880, 912, 0, 768, 768, 768, 0, 0], [288, 768, 960, 960, 992, 0, 768, 768, 0, 0], [288, 768, 960, 960, 864, 0, 768, 768, 0, 0], [288, 768, 960, 992, 992, 0, 768, 768, 0, 0], [288, 768, 960, 992, 864, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_048.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_049.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_050.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_051.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo017_excludes (r := [288, 768, 960, 960, 992, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo017_excludes (r := [288, 768, 960, 960, 864, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_054.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_055.excludes order after

theorem typed_original_dispositions_27_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock27.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock27.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock27.extract 56 64).toList = [[272, 864, 928, 976, 0, 768, 768, 768, 0, 0], [272, 864, 944, 976, 0, 768, 768, 768, 0, 0], [288, 768, 960, 864, 928, 0, 768, 768, 0, 0], [288, 768, 992, 992, 992, 0, 768, 768, 0, 0], [288, 768, 992, 992, 864, 0, 768, 768, 0, 0], [272, 880, 944, 976, 0, 768, 768, 768, 0, 0], [288, 768, 992, 864, 928, 0, 768, 768, 0, 0], [320, 768, 768, 960, 960, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo017_excludes (r := [272, 864, 928, 976, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_057.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_058.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_059.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_060.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_061.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_062.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_063.excludes order after

#print axioms typed_original_dispositions_27_032
#print axioms typed_original_dispositions_27_040
#print axioms typed_original_dispositions_27_048
#print axioms typed_original_dispositions_27_056
end FiniteTopology.R865TenTargetReplay
