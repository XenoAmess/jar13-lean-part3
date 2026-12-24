module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenImmediateOrdTwo015
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0084
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1680
public import FiniteTopologyR865TenOriginalFirstTwoWindow0106
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1248
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1372
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1260
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1000
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1060
public import FiniteTopologyR865OriginalTenImmediateOrdTwo016
public import FiniteTopologyR865OriginalTenImmediateCollapse000
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1004
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1660
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1616
public import FiniteTopologyR865TenOriginalFirstTwoWindow0021
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1048
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0816
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0908
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0208
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0384
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0044
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0628

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_22_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock22.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock22.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock22.extract 96 104).toList = [[1000, 1016, 1016, 640, 992, 896, 384, 0, 0, 0], [1000, 1016, 1016, 896, 992, 384, 640, 0, 0, 0], [984, 1016, 1016, 832, 320, 960, 0, 768, 0, 0], [984, 1016, 1000, 832, 320, 960, 0, 768, 0, 0], [984, 1016, 1008, 832, 320, 960, 0, 768, 0, 0], [984, 1000, 1008, 832, 320, 960, 0, 768, 0, 0], [640, 992, 992, 992, 992, 896, 384, 0, 0, 0], [640, 992, 992, 992, 960, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo015_excludes (r := [1000, 1016, 1016, 640, 992, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_097.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_098.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0106_excludes (r := [984, 1016, 1000, 832, 320, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo015_excludes (r := [984, 1016, 1008, 832, 320, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo015_excludes (r := [984, 1000, 1008, 832, 320, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo015_excludes (r := [640, 992, 992, 992, 992, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_103.excludes order after

theorem typed_original_dispositions_22_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock22.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock22.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock22.extract 104 112).toList = [[944, 944, 992, 992, 896, 384, 640, 0, 0, 0], [944, 944, 992, 960, 896, 384, 640, 0, 0, 0], [640, 992, 992, 960, 960, 896, 384, 0, 0, 0], [944, 944, 960, 960, 896, 384, 640, 0, 0, 0], [640, 1016, 1016, 992, 992, 896, 384, 0, 0, 0], [1020, 1020, 640, 992, 992, 896, 384, 0, 0, 0], [992, 1016, 1016, 640, 992, 896, 384, 0, 0, 0], [944, 976, 944, 976, 896, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_104.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_105.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_106.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_107.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo015_excludes (r := [640, 1016, 1016, 992, 992, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo015_excludes (r := [1020, 1020, 640, 992, 992, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo016_excludes (r := [992, 1016, 1016, 640, 992, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo016_excludes (r := [944, 976, 944, 976, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_22_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock22.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock22.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock22.extract 112 120).toList = [[944, 976, 944, 992, 896, 384, 640, 0, 0, 0], [944, 976, 944, 960, 896, 384, 640, 0, 0, 0], [944, 976, 992, 992, 896, 384, 640, 0, 0, 0], [944, 976, 992, 928, 896, 384, 640, 0, 0, 0], [944, 976, 928, 960, 896, 384, 640, 0, 0, 0], [968, 1016, 1016, 832, 320, 960, 0, 768, 0, 0], [968, 1016, 1008, 832, 320, 960, 0, 768, 0, 0], [320, 976, 1008, 1008, 832, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo016_excludes (r := [944, 976, 944, 992, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo016_excludes (r := [944, 976, 944, 960, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldCollapse000_excludes (r := [944, 976, 992, 992, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo016_excludes (r := [944, 976, 992, 928, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_116.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_117.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo016_excludes (r := [968, 1016, 1008, 832, 320, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_119.excludes order after

theorem typed_original_dispositions_22_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock22.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock22.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock22.extract 120 128).toList = [[896, 992, 992, 992, 992, 384, 640, 0, 0, 0], [896, 992, 992, 992, 928, 384, 640, 0, 0, 0], [896, 992, 992, 928, 928, 384, 640, 0, 0, 0], [896, 992, 992, 928, 960, 384, 640, 0, 0, 0], [896, 1016, 1016, 992, 992, 384, 640, 0, 0, 0], [1020, 1020, 896, 992, 992, 384, 640, 0, 0, 0], [992, 1016, 1016, 896, 992, 384, 640, 0, 0, 0], [896, 992, 928, 960, 928, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0021_excludes (r := [896, 992, 992, 992, 992, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_121.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_122.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_123.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_124.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_125.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_126.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_127.excludes order after

#print axioms typed_original_dispositions_22_096
#print axioms typed_original_dispositions_22_104
#print axioms typed_original_dispositions_22_112
#print axioms typed_original_dispositions_22_120
end FiniteTopology.R865TenTargetReplay
