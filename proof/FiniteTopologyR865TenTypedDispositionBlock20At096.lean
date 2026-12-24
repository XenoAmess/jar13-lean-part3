module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0696
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0776
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0580
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0364
public import FiniteTopologyR865TenOriginalFirstTwoWindow0007
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0844
public import FiniteTopologyR865OriginalTenImmediateOrdTwo013
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0764
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0416
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0876
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0544
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0312
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0368
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0064
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0156
public import FiniteTopologyR865TenOriginalFirstTwoWindow0033
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1292
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1312
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0928
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0976
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0500
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0980
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0420
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1164
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0720
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0160
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0200

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_20_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock20.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock20.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock20.extract 96 104).toList = [[896, 1008, 976, 928, 384, 640, 384, 0, 0, 0], [896, 384, 992, 992, 992, 384, 640, 0, 0, 0], [896, 384, 992, 992, 928, 384, 640, 0, 0, 0], [896, 384, 992, 992, 960, 384, 640, 0, 0, 0], [896, 384, 992, 928, 960, 384, 640, 0, 0, 0], [896, 944, 992, 464, 384, 640, 384, 0, 0, 0], [896, 944, 992, 976, 384, 640, 384, 0, 0, 0], [800, 288, 960, 960, 960, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_096.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_097.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_098.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_099.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_100.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0007_excludes (r := [896, 944, 992, 464, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_102.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo013_excludes (r := [800, 288, 960, 960, 960, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_20_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock20.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock20.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock20.extract 104 112).toList = [[800, 288, 960, 960, 992, 0, 768, 768, 0, 0], [800, 288, 960, 960, 864, 0, 768, 768, 0, 0], [800, 288, 960, 992, 992, 0, 768, 768, 0, 0], [800, 288, 960, 992, 864, 0, 768, 768, 0, 0], [800, 288, 960, 864, 928, 0, 768, 768, 0, 0], [800, 288, 992, 992, 992, 0, 768, 768, 0, 0], [800, 288, 992, 992, 864, 0, 768, 768, 0, 0], [800, 288, 992, 864, 928, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_104.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_105.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_106.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_107.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_108.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_109.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_110.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_111.excludes order after

theorem typed_original_dispositions_20_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock20.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock20.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock20.extract 112 120).toList = [[832, 320, 768, 960, 960, 960, 0, 768, 0, 0], [832, 320, 320, 960, 960, 960, 0, 768, 0, 0], [1020, 1020, 896, 384, 640, 768, 384, 0, 0, 0], [384, 1016, 1016, 896, 384, 640, 768, 0, 0, 0], [768, 1016, 1016, 896, 384, 640, 384, 0, 0, 0], [768, 384, 1008, 1008, 896, 384, 640, 0, 0, 0], [640, 768, 1008, 1008, 896, 384, 384, 0, 0, 0], [640, 768, 384, 992, 992, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_112.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_113.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0033_excludes (r := [1020, 1020, 896, 384, 640, 768, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_115.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_116.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_117.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_118.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_119.excludes order after

theorem typed_original_dispositions_20_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock20.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock20.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock20.extract 120 128).toList = [[384, 384, 1008, 1008, 896, 640, 768, 0, 0, 0], [384, 768, 384, 992, 992, 896, 640, 0, 0, 0], [896, 1016, 1016, 384, 640, 768, 384, 0, 0, 0], [896, 384, 1008, 1008, 384, 640, 768, 0, 0, 0], [896, 768, 1008, 1008, 384, 640, 384, 0, 0, 0], [896, 768, 384, 992, 992, 384, 640, 0, 0, 0], [800, 288, 544, 960, 960, 0, 768, 768, 0, 0], [800, 288, 544, 960, 992, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_120.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_121.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_122.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_123.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_124.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_125.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_126.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_127.excludes order after

#print axioms typed_original_dispositions_20_096
#print axioms typed_original_dispositions_20_104
#print axioms typed_original_dispositions_20_112
#print axioms typed_original_dispositions_20_120
end FiniteTopology.R865TenTargetReplay
