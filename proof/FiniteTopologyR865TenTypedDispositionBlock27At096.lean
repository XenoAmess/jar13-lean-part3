module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1168
public import FiniteTopologyR865OriginalTenImmediateOrdTwo018
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1240
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0956
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0920
public import FiniteTopologyR865OriginalTenImmediateCollapse000
public import FiniteTopologyR865OriginalTenImmediateOrdTwo019
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0688
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0672
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0428
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0124
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0768
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0500
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0724
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0548
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0076

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_27_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock27.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock27.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock27.extract 96 104).toList = [[1016, 936, 976, 384, 640, 384, 640, 0, 0, 0], [640, 1008, 1008, 1008, 384, 640, 384, 0, 0, 0], [640, 1008, 1008, 944, 384, 640, 384, 0, 0, 0], [640, 1008, 1008, 464, 384, 640, 384, 0, 0, 0], [640, 1008, 1008, 976, 384, 640, 384, 0, 0, 0], [640, 1008, 1008, 912, 384, 640, 384, 0, 0, 0], [640, 1008, 1008, 928, 384, 640, 384, 0, 0, 0], [952, 984, 992, 384, 640, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_096.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo018_excludes (r := [640, 1008, 1008, 1008, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo018_excludes (r := [640, 1008, 1008, 944, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo018_excludes (r := [640, 1008, 1008, 464, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_100.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_101.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_102.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldCollapse000_excludes (r := [952, 984, 992, 384, 640, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_27_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock27.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock27.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock27.extract 104 112).toList = [[640, 1008, 944, 464, 384, 640, 384, 0, 0, 0], [640, 1008, 944, 976, 384, 640, 384, 0, 0, 0], [640, 1008, 944, 992, 384, 640, 384, 0, 0, 0], [640, 1008, 944, 960, 384, 640, 384, 0, 0, 0], [952, 1000, 984, 384, 640, 384, 640, 0, 0, 0], [952, 1000, 720, 384, 640, 384, 640, 0, 0, 0], [952, 1000, 976, 384, 640, 384, 640, 0, 0, 0], [640, 1008, 464, 928, 384, 640, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo018_excludes (r := [640, 1008, 944, 464, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_105.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo018_excludes (r := [640, 1008, 944, 992, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo018_excludes (r := [640, 1008, 944, 960, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo019_excludes (r := [952, 1000, 984, 384, 640, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo019_excludes (r := [952, 1000, 720, 384, 640, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo019_excludes (r := [952, 1000, 976, 384, 640, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_111.excludes order after

theorem typed_original_dispositions_27_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock27.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock27.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock27.extract 112 120).toList = [[640, 1008, 976, 928, 384, 640, 384, 0, 0, 0], [384, 640, 992, 992, 992, 384, 640, 0, 0, 0], [384, 640, 992, 992, 928, 384, 640, 0, 0, 0], [384, 944, 976, 736, 384, 640, 640, 0, 0, 0], [384, 944, 976, 992, 384, 640, 640, 0, 0, 0], [384, 640, 992, 928, 960, 384, 640, 0, 0, 0], [288, 288, 960, 960, 960, 0, 768, 768, 0, 0], [288, 288, 960, 960, 992, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_112.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo019_excludes (r := [384, 640, 992, 992, 992, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_114.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo019_excludes (r := [384, 944, 976, 736, 384, 640, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo019_excludes (r := [384, 944, 976, 992, 384, 640, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_117.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo019_excludes (r := [288, 288, 960, 960, 960, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo019_excludes (r := [288, 288, 960, 960, 992, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_27_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock27.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock27.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock27.extract 120 128).toList = [[288, 288, 960, 960, 864, 0, 768, 768, 0, 0], [288, 288, 960, 992, 992, 0, 768, 768, 0, 0], [288, 288, 960, 992, 864, 0, 768, 768, 0, 0], [288, 288, 960, 864, 928, 0, 768, 768, 0, 0], [288, 288, 992, 992, 992, 0, 768, 768, 0, 0], [288, 288, 992, 992, 864, 0, 768, 768, 0, 0], [288, 288, 992, 864, 928, 0, 768, 768, 0, 0], [320, 768, 320, 960, 960, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo019_excludes (r := [288, 288, 960, 960, 864, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_121.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_122.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo019_excludes (r := [288, 288, 960, 864, 928, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_124.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_125.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo019_excludes (r := [288, 288, 992, 864, 928, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_127.excludes order after

#print axioms typed_original_dispositions_27_096
#print axioms typed_original_dispositions_27_104
#print axioms typed_original_dispositions_27_112
#print axioms typed_original_dispositions_27_120
end FiniteTopology.R865TenTargetReplay
