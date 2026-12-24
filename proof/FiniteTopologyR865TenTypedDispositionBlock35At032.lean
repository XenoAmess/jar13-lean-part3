module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1544
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1524
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1392
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1564
public import FiniteTopologyR865TenOriginalFirstTwoWindow0101
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1424
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1176
public import FiniteTopologyR865OriginalTenImmediateOrdTwo022
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1364
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1520
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1396
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1400
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1216
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1316
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1072
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1128
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0784
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1008
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0912
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0636
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0348
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0148
public import FiniteTopologyR865OriginalTenImmediateOrdTwo023

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_35_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock35.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock35.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock35.extract 32 40).toList = [[640, 1008, 1008, 944, 896, 896, 384, 0, 0, 0], [640, 1008, 1008, 976, 896, 896, 384, 0, 0, 0], [640, 1008, 1008, 960, 896, 896, 384, 0, 0, 0], [952, 984, 1000, 896, 896, 384, 640, 0, 0, 0], [952, 984, 992, 896, 896, 384, 640, 0, 0, 0], [640, 1008, 944, 976, 896, 896, 384, 0, 0, 0], [640, 1008, 944, 960, 896, 896, 384, 0, 0, 0], [952, 1000, 1008, 896, 896, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_032.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_033.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_034.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_035.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0101_excludes (r := [952, 984, 992, 896, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_037.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_038.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo022_excludes (r := [952, 1000, 1008, 896, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_35_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock35.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock35.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock35.extract 40 48).toList = [[952, 1000, 976, 896, 896, 384, 640, 0, 0, 0], [640, 1008, 976, 992, 896, 896, 384, 0, 0, 0], [384, 640, 992, 992, 992, 896, 896, 0, 0, 0], [920, 1000, 1008, 896, 896, 384, 640, 0, 0, 0], [640, 944, 976, 992, 896, 896, 384, 0, 0, 0], [896, 1008, 1008, 1008, 896, 384, 640, 0, 0, 0], [896, 1008, 1008, 944, 896, 384, 640, 0, 0, 0], [896, 1008, 1008, 992, 896, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo022_excludes (r := [952, 1000, 976, 896, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo022_excludes (r := [640, 1008, 976, 992, 896, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_042.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo022_excludes (r := [920, 1000, 1008, 896, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo022_excludes (r := [640, 944, 976, 992, 896, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_045.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_046.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_047.excludes order after

theorem typed_original_dispositions_35_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock35.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock35.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock35.extract 48 56).toList = [[896, 1008, 1008, 928, 896, 384, 640, 0, 0, 0], [896, 1008, 944, 976, 896, 384, 640, 0, 0, 0], [896, 1008, 944, 992, 896, 384, 640, 0, 0, 0], [896, 1008, 944, 960, 896, 384, 640, 0, 0, 0], [896, 640, 992, 992, 992, 896, 384, 0, 0, 0], [896, 640, 992, 992, 960, 896, 384, 0, 0, 0], [896, 944, 976, 992, 896, 384, 640, 0, 0, 0], [896, 896, 992, 992, 992, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_048.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_049.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_050.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_051.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_052.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_053.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_054.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_055.excludes order after

theorem typed_original_dispositions_35_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock35.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock35.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock35.extract 56 64).toList = [[896, 896, 992, 992, 928, 384, 640, 0, 0, 0], [896, 896, 992, 928, 960, 384, 640, 0, 0, 0], [832, 832, 320, 960, 960, 960, 0, 768, 0, 0], [1020, 1020, 384, 640, 768, 384, 384, 0, 0, 0], [384, 1016, 1016, 384, 640, 768, 384, 0, 0, 0], [384, 384, 1008, 1008, 384, 640, 768, 0, 0, 0], [768, 1016, 1016, 384, 640, 384, 384, 0, 0, 0], [768, 384, 1008, 1008, 384, 640, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_056.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_057.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_058.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo022_excludes (r := [1020, 1020, 384, 640, 768, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo023_excludes (r := [384, 1016, 1016, 384, 640, 768, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo023_excludes (r := [384, 384, 1008, 1008, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo023_excludes (r := [768, 1016, 1016, 384, 640, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo023_excludes (r := [768, 384, 1008, 1008, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_35_032
#print axioms typed_original_dispositions_35_040
#print axioms typed_original_dispositions_35_048
#print axioms typed_original_dispositions_35_056
end FiniteTopology.R865TenTargetReplay
