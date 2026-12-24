module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0240
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0380
public import FiniteTopologyR865TenOriginalFirstTwoWindow0110
public import FiniteTopologyR865TenOriginalFirstTwoWindow0107
public import FiniteTopologyR865TenOriginalFirstTwoWindow0041
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1480
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1128
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0812
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1352
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0964
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0484
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0860
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0168
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1636
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1612
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1624
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1584
public import FiniteTopologyR865TenOriginalFirstTwoWindow0043
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1552
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1596
public import FiniteTopologyR865TenOriginalFirstTwoWindow0037
public import FiniteTopologyR865TenOriginalFirstTwoWindow0036
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1496
public import FiniteTopologyR865TenOriginalFirstTwoWindow0028
public import FiniteTopologyR865OriginalTenImmediateOrdTwo022
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1580

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_35_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock35.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock35.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock35.extract 0 8).toList = [[800, 800, 288, 960, 992, 0, 768, 768, 0, 0], [800, 800, 288, 992, 992, 0, 768, 768, 0, 0], [832, 832, 320, 768, 960, 960, 0, 768, 0, 0], [832, 832, 320, 320, 960, 960, 0, 768, 0, 0], [1020, 1020, 896, 896, 384, 640, 768, 0, 0, 0], [768, 1016, 1016, 896, 896, 384, 640, 0, 0, 0], [640, 768, 1008, 1008, 896, 896, 384, 0, 0, 0], [384, 640, 768, 992, 992, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_000.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_001.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0110_excludes (r := [832, 832, 320, 768, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0107_excludes (r := [832, 832, 320, 320, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0041_excludes (r := [1020, 1020, 896, 896, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_005.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_006.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_007.excludes order after

theorem typed_original_dispositions_35_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock35.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock35.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock35.extract 8 16).toList = [[896, 1016, 1016, 896, 384, 640, 768, 0, 0, 0], [896, 768, 1008, 1008, 896, 384, 640, 0, 0, 0], [896, 640, 768, 992, 992, 896, 384, 0, 0, 0], [896, 896, 1008, 1008, 384, 640, 768, 0, 0, 0], [896, 896, 768, 992, 992, 384, 640, 0, 0, 0], [832, 832, 320, 576, 960, 960, 0, 768, 0, 0], [1016, 1016, 1016, 896, 896, 384, 640, 0, 0, 0], [1016, 1016, 952, 896, 896, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_008.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_009.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_010.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_011.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_012.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0110_excludes (r := [832, 832, 320, 576, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_014.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_015.excludes order after

theorem typed_original_dispositions_35_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock35.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock35.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock35.extract 16 24).toList = [[1016, 1016, 920, 896, 896, 384, 640, 0, 0, 0], [1016, 1016, 1000, 896, 896, 384, 640, 0, 0, 0], [1016, 1016, 936, 896, 896, 384, 640, 0, 0, 0], [1016, 1016, 992, 896, 896, 384, 640, 0, 0, 0], [1016, 1016, 928, 896, 896, 384, 640, 0, 0, 0], [1016, 952, 984, 896, 896, 384, 640, 0, 0, 0], [1016, 952, 1000, 896, 896, 384, 640, 0, 0, 0], [1016, 952, 968, 896, 896, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_016.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_017.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_018.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0043_excludes (r := [1016, 1016, 992, 896, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_020.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_021.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_022.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0037_excludes (r := [1016, 952, 968, 896, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_35_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock35.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock35.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock35.extract 24 32).toList = [[1016, 952, 992, 896, 896, 384, 640, 0, 0, 0], [1016, 952, 960, 896, 896, 384, 640, 0, 0, 0], [1016, 920, 1000, 896, 896, 384, 640, 0, 0, 0], [1016, 920, 992, 896, 896, 384, 640, 0, 0, 0], [1016, 1000, 1008, 896, 896, 384, 640, 0, 0, 0], [1016, 1000, 944, 896, 896, 384, 640, 0, 0, 0], [1016, 936, 976, 896, 896, 384, 640, 0, 0, 0], [640, 1008, 1008, 1008, 896, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0036_excludes (r := [1016, 952, 992, 896, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_025.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0037_excludes (r := [1016, 920, 1000, 896, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0028_excludes (r := [1016, 920, 992, 896, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo022_excludes (r := [1016, 1000, 1008, 896, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo022_excludes (r := [1016, 1000, 944, 896, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo022_excludes (r := [1016, 936, 976, 896, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_031.excludes order after

#print axioms typed_original_dispositions_35_000
#print axioms typed_original_dispositions_35_008
#print axioms typed_original_dispositions_35_016
#print axioms typed_original_dispositions_35_024
end FiniteTopology.R865TenTargetReplay
