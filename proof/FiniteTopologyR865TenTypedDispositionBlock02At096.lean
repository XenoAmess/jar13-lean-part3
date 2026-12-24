module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1332
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1144
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1424
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1148
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1220
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1016
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1020
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1708
public import FiniteTopologyR865TenOriginalFirstTwoWindow0111
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1696
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1672
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1192
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1404
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1196
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors002_110
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1048
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1700
public import FiniteTopologyR865OriginalTenImmediateOrdTwo002
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1652
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1636
public import FiniteTopologyR865TenOriginalFirstTwoWindow0066
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1092
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0968
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1184
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0892
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0740
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0564
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0620
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0208

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_02_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock02.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock02.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock02.extract 96 104).toList = [[1008, 864, 944, 944, 0, 768, 768, 768, 0, 0], [1008, 864, 944, 816, 0, 768, 768, 768, 0, 0], [1008, 864, 944, 976, 0, 768, 768, 768, 0, 0], [1008, 864, 944, 848, 0, 768, 768, 768, 0, 0], [1008, 864, 944, 912, 0, 768, 768, 768, 0, 0], [1008, 864, 912, 816, 0, 768, 768, 768, 0, 0], [1008, 864, 912, 912, 0, 768, 768, 768, 0, 0], [984, 1008, 1016, 0, 768, 960, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_096.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_097.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_098.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_099.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_100.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_101.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_102.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_103.excludes order after

theorem typed_original_dispositions_02_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock02.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock02.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock02.extract 104 112).toList = [[984, 1008, 1000, 0, 768, 960, 768, 768, 0, 0], [984, 1016, 1016, 0, 768, 960, 768, 768, 0, 0], [984, 1016, 1000, 0, 768, 960, 768, 768, 0, 0], [1008, 880, 880, 912, 0, 768, 768, 768, 0, 0], [1008, 880, 944, 880, 0, 768, 768, 768, 0, 0], [1008, 880, 944, 816, 0, 768, 768, 768, 0, 0], [1008, 880, 944, 976, 0, 768, 768, 768, 0, 0], [1008, 880, 944, 848, 0, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0111_excludes (r := [984, 1008, 1000, 0, 768, 960, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_105.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_106.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_107.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_108.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_109.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst002_110.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_111.excludes order after

theorem typed_original_dispositions_02_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock02.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock02.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock02.extract 112 120).toList = [[1008, 880, 912, 816, 0, 768, 768, 768, 0, 0], [1008, 880, 912, 912, 0, 768, 768, 768, 0, 0], [1000, 1016, 1016, 768, 992, 0, 768, 768, 0, 0], [1008, 816, 848, 912, 0, 768, 768, 768, 0, 0], [984, 1016, 1016, 768, 768, 960, 0, 768, 0, 0], [984, 1016, 1000, 768, 768, 960, 0, 768, 0, 0], [984, 1000, 1008, 768, 768, 960, 0, 768, 0, 0], [768, 960, 960, 992, 992, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_112.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_113.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_114.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo002_excludes (r := [1008, 816, 848, 912, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_116.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_117.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0066_excludes (r := [984, 1000, 1008, 768, 768, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_119.excludes order after

theorem typed_original_dispositions_02_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock02.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock02.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock02.extract 120 128).toList = [[768, 960, 960, 992, 864, 0, 768, 768, 0, 0], [864, 864, 944, 944, 0, 768, 768, 768, 0, 0], [864, 864, 944, 976, 0, 768, 768, 768, 0, 0], [864, 864, 944, 912, 0, 768, 768, 768, 0, 0], [768, 960, 960, 864, 864, 0, 768, 768, 0, 0], [768, 960, 960, 864, 928, 0, 768, 768, 0, 0], [864, 864, 912, 912, 0, 768, 768, 768, 0, 0], [1020, 1020, 0, 768, 960, 960, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_120.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_121.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_122.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_123.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_124.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_125.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_126.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_127.excludes order after

#print axioms typed_original_dispositions_02_096
#print axioms typed_original_dispositions_02_104
#print axioms typed_original_dispositions_02_112
#print axioms typed_original_dispositions_02_120
end FiniteTopology.R865TenTargetReplay
