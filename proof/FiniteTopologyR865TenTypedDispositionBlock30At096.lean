module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1004
public import FiniteTopologyR865OriginalTenImmediateOrdTwo019
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0700
public import FiniteTopologyR865OriginalTenImmediateOrdTwo020
public import FiniteTopologyR865TenOriginalFirstTwoWindow0017
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1264
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0912
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0852
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1032
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0800
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1068
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0584
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0644
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1008
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1136
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0856

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_30_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock30.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock30.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock30.extract 96 104).toList = [[1008, 976, 928, 928, 384, 640, 384, 0, 0, 0], [1000, 1016, 1016, 288, 992, 0, 768, 768, 0, 0], [1008, 912, 960, 928, 384, 640, 384, 0, 0, 0], [984, 1016, 1016, 320, 768, 960, 0, 768, 0, 0], [984, 1016, 1000, 320, 768, 960, 0, 768, 0, 0], [984, 1016, 1008, 320, 768, 960, 0, 768, 0, 0], [984, 1000, 1008, 320, 768, 960, 0, 768, 0, 0], [384, 992, 992, 992, 928, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_096.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo019_excludes (r := [1000, 1016, 1016, 288, 992, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_098.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo019_excludes (r := [984, 1016, 1016, 320, 768, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo020_excludes (r := [984, 1016, 1000, 320, 768, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo020_excludes (r := [984, 1016, 1008, 320, 768, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo020_excludes (r := [984, 1000, 1008, 320, 768, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_103.excludes order after

theorem typed_original_dispositions_30_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock30.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock30.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock30.extract 104 112).toList = [[944, 944, 464, 976, 384, 640, 384, 0, 0, 0], [944, 944, 464, 960, 384, 640, 384, 0, 0, 0], [944, 944, 976, 976, 384, 640, 384, 0, 0, 0], [944, 944, 976, 960, 384, 640, 384, 0, 0, 0], [384, 992, 992, 928, 928, 384, 640, 0, 0, 0], [384, 992, 992, 928, 960, 384, 640, 0, 0, 0], [944, 944, 960, 960, 384, 640, 384, 0, 0, 0], [944, 464, 976, 928, 384, 640, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0017_excludes (r := [944, 944, 464, 976, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo020_excludes (r := [944, 944, 464, 960, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_106.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo020_excludes (r := [944, 944, 976, 960, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_108.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_109.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_110.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_111.excludes order after

theorem typed_original_dispositions_30_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock30.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock30.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock30.extract 112 120).toList = [[944, 464, 960, 928, 384, 640, 384, 0, 0, 0], [944, 976, 976, 928, 384, 640, 384, 0, 0, 0], [944, 976, 960, 928, 384, 640, 384, 0, 0, 0], [384, 992, 928, 928, 960, 384, 640, 0, 0, 0], [384, 992, 928, 960, 960, 384, 640, 0, 0, 0], [968, 1016, 1016, 320, 768, 960, 0, 768, 0, 0], [968, 1016, 1008, 320, 768, 960, 0, 768, 0, 0], [768, 976, 1008, 1008, 320, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_112.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_113.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_114.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_115.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_116.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo020_excludes (r := [968, 1016, 1016, 320, 768, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo020_excludes (r := [968, 1016, 1008, 320, 768, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo020_excludes (r := [768, 976, 1008, 1008, 320, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_30_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock30.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock30.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock30.extract 120 128).toList = [[944, 992, 944, 976, 384, 640, 384, 0, 0, 0], [944, 992, 944, 960, 384, 640, 384, 0, 0, 0], [944, 992, 464, 976, 384, 640, 384, 0, 0, 0], [944, 992, 464, 912, 384, 640, 384, 0, 0, 0], [944, 992, 976, 976, 384, 640, 384, 0, 0, 0], [944, 992, 976, 912, 384, 640, 384, 0, 0, 0], [944, 992, 976, 928, 384, 640, 384, 0, 0, 0], [944, 992, 912, 960, 384, 640, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo020_excludes (r := [944, 992, 944, 976, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_121.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0017_excludes (r := [944, 992, 464, 976, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo020_excludes (r := [944, 992, 464, 912, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_124.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo020_excludes (r := [944, 992, 976, 912, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_126.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_127.excludes order after

#print axioms typed_original_dispositions_30_096
#print axioms typed_original_dispositions_30_104
#print axioms typed_original_dispositions_30_112
#print axioms typed_original_dispositions_30_120
end FiniteTopology.R865TenTargetReplay
