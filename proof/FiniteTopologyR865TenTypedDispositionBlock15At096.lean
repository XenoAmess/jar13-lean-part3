module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1692
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1712
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1668
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1656
public import FiniteTopologyR865OriginalTenImmediateOrdTwo009
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1312
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1380
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1232
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1320
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1204
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0932
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1060
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1396
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1288
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1160
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1664
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1616
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1244
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0968
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0948
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0716
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0796
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1728
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1720
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1644

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_15_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock15.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock15.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock15.extract 96 104).toList = [[1000, 1016, 1008, 800, 960, 0, 768, 768, 0, 0], [1000, 1016, 1016, 800, 992, 0, 768, 768, 0, 0], [984, 1016, 1016, 832, 768, 960, 0, 768, 0, 0], [984, 1016, 1000, 832, 768, 960, 0, 768, 0, 0], [984, 1016, 1008, 832, 768, 960, 0, 768, 0, 0], [984, 1000, 1008, 832, 768, 960, 0, 768, 0, 0], [384, 992, 992, 992, 960, 896, 384, 0, 0, 0], [944, 944, 480, 992, 896, 384, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_096.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_097.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_098.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_099.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo009_excludes (r := [984, 1016, 1008, 832, 768, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo009_excludes (r := [984, 1000, 1008, 832, 768, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_102.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_103.excludes order after

theorem typed_original_dispositions_15_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock15.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock15.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock15.extract 104 112).toList = [[944, 944, 480, 960, 896, 384, 384, 0, 0, 0], [944, 944, 992, 992, 896, 384, 384, 0, 0, 0], [944, 944, 992, 960, 896, 384, 384, 0, 0, 0], [384, 992, 992, 960, 960, 896, 384, 0, 0, 0], [944, 944, 960, 960, 896, 384, 384, 0, 0, 0], [944, 976, 944, 992, 896, 384, 384, 0, 0, 0], [944, 976, 944, 960, 896, 384, 384, 0, 0, 0], [944, 976, 480, 992, 896, 384, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_104.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_105.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_106.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_107.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_108.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_109.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_110.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_111.excludes order after

theorem typed_original_dispositions_15_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock15.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock15.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock15.extract 112 120).toList = [[944, 976, 480, 928, 896, 384, 384, 0, 0, 0], [944, 976, 992, 992, 896, 384, 384, 0, 0, 0], [944, 976, 992, 928, 896, 384, 384, 0, 0, 0], [944, 976, 928, 960, 896, 384, 384, 0, 0, 0], [968, 1016, 1016, 832, 768, 960, 0, 768, 0, 0], [968, 1016, 1008, 832, 768, 960, 0, 768, 0, 0], [768, 976, 1008, 1008, 832, 960, 0, 768, 0, 0], [800, 960, 960, 960, 992, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_112.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_113.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_114.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo009_excludes (r := [944, 976, 928, 960, 896, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_116.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo009_excludes (r := [968, 1016, 1008, 832, 768, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_118.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_119.excludes order after

theorem typed_original_dispositions_15_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock15.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock15.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock15.extract 120 128).toList = [[800, 960, 960, 960, 864, 0, 768, 768, 0, 0], [800, 960, 960, 992, 992, 0, 768, 768, 0, 0], [800, 960, 960, 992, 864, 0, 768, 768, 0, 0], [800, 960, 960, 864, 864, 0, 768, 768, 0, 0], [800, 960, 960, 864, 928, 0, 768, 768, 0, 0], [776, 1008, 1016, 0, 960, 960, 768, 768, 0, 0], [776, 1016, 1016, 0, 960, 960, 768, 768, 0, 0], [784, 960, 1008, 1008, 0, 960, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_120.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_121.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_122.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_123.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_124.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_125.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_126.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_127.excludes order after

#print axioms typed_original_dispositions_15_096
#print axioms typed_original_dispositions_15_104
#print axioms typed_original_dispositions_15_112
#print axioms typed_original_dispositions_15_120
end FiniteTopology.R865TenTargetReplay
