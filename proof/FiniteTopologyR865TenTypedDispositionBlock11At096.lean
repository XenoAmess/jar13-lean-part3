module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0496
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0712
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0604
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0760
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0872
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0292
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0836
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0516
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0364
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0108
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1436
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1288
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1124
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1044
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0500
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1744
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1680
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1464
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1336
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1156
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1748
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1736
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1672
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0944
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1012
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0152
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1732
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1660
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1760
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0380

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_11_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock11.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock11.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock11.extract 96 104).toList = [[800, 768, 960, 960, 864, 0, 768, 768, 0, 0], [800, 768, 960, 992, 992, 0, 768, 768, 0, 0], [800, 768, 960, 992, 864, 0, 768, 768, 0, 0], [784, 864, 928, 976, 0, 768, 768, 768, 0, 0], [784, 864, 944, 976, 0, 768, 768, 768, 0, 0], [800, 768, 960, 864, 928, 0, 768, 768, 0, 0], [800, 768, 992, 992, 992, 0, 768, 768, 0, 0], [800, 768, 992, 992, 864, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_096.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_097.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_098.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_099.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_100.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_101.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_102.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_103.excludes order after

theorem typed_original_dispositions_11_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock11.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock11.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock11.extract 104 112).toList = [[784, 880, 944, 976, 0, 768, 768, 768, 0, 0], [800, 768, 992, 864, 928, 0, 768, 768, 0, 0], [832, 768, 768, 960, 960, 960, 0, 768, 0, 0], [960, 960, 960, 992, 992, 0, 768, 768, 0, 0], [960, 960, 960, 992, 864, 0, 768, 768, 0, 0], [960, 960, 960, 864, 864, 0, 768, 768, 0, 0], [960, 960, 960, 864, 928, 0, 768, 768, 0, 0], [1020, 1020, 0, 960, 960, 960, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_104.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_105.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_106.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_107.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_108.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_109.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_110.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_111.excludes order after

theorem typed_original_dispositions_11_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock11.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock11.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock11.extract 112 120).toList = [[960, 1016, 1016, 0, 960, 960, 768, 768, 0, 0], [960, 960, 1008, 1008, 0, 960, 768, 768, 0, 0], [960, 960, 992, 992, 992, 0, 768, 768, 0, 0], [960, 960, 992, 992, 864, 0, 768, 768, 0, 0], [960, 960, 992, 864, 864, 0, 768, 768, 0, 0], [960, 960, 992, 864, 928, 0, 768, 768, 0, 0], [968, 1008, 1016, 0, 960, 960, 768, 768, 0, 0], [968, 1016, 1016, 0, 960, 960, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_112.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_113.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_114.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_115.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_116.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_117.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_118.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_119.excludes order after

theorem typed_original_dispositions_11_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock11.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock11.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock11.extract 120 128).toList = [[960, 976, 1008, 1008, 0, 960, 768, 768, 0, 0], [960, 960, 864, 864, 864, 0, 768, 768, 0, 0], [960, 960, 864, 928, 864, 0, 768, 768, 0, 0], [840, 1008, 1016, 0, 960, 960, 768, 768, 0, 0], [840, 1016, 1016, 0, 960, 960, 768, 768, 0, 0], [960, 848, 1008, 1008, 0, 960, 768, 768, 0, 0], [1008, 1016, 1016, 0, 960, 960, 768, 768, 0, 0], [1008, 1016, 984, 0, 960, 960, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_120.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_121.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_122.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_123.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_124.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_125.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_126.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_127.excludes order after

#print axioms typed_original_dispositions_11_096
#print axioms typed_original_dispositions_11_104
#print axioms typed_original_dispositions_11_112
#print axioms typed_original_dispositions_11_120
end FiniteTopology.R865TenTargetReplay
