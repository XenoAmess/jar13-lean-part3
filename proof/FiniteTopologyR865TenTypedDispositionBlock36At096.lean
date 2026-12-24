module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1604
public import FiniteTopologyR865OriginalTenGeometricDonors1648
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1568
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1460
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0892
public import FiniteTopologyR865TenOriginalFirstTwoWindow0099
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1528
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1588
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1580
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1524
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1376
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1740
public import FiniteTopologyR865OriginalTenImmediateOrdTwo026
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1512
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1732
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1704
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1680
public import FiniteTopologyR865TenOriginalFirstTwoWindow0101
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1484
public import FiniteTopologyR865TenOriginalFirstTwoWindow0126
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1456
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1268
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1760
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0596
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1356
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1100
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1752

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_36_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock36.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock36.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock36.extract 96 104).toList = [[1008, 1008, 976, 976, 896, 896, 384, 0, 0, 0], [1008, 1008, 976, 992, 896, 896, 384, 0, 0, 0], [1008, 1008, 976, 960, 896, 896, 384, 0, 0, 0], [1008, 1008, 960, 960, 896, 896, 384, 0, 0, 0], [1020, 1020, 1008, 1008, 896, 896, 384, 0, 0, 0], [1008, 944, 944, 976, 896, 896, 384, 0, 0, 0], [1008, 944, 944, 960, 896, 896, 384, 0, 0, 0], [1008, 944, 976, 976, 896, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_096.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_097.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_098.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_099.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_100.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0099_excludes (r := [1008, 944, 944, 976, 896, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_102.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_103.excludes order after

theorem typed_original_dispositions_36_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock36.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock36.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock36.extract 104 112).toList = [[1008, 944, 976, 992, 896, 896, 384, 0, 0, 0], [1008, 944, 976, 960, 896, 896, 384, 0, 0, 0], [1008, 944, 960, 960, 896, 896, 384, 0, 0, 0], [1000, 1016, 1016, 384, 992, 896, 896, 0, 0, 0], [1008, 976, 992, 976, 896, 896, 384, 0, 0, 0], [1008, 976, 992, 960, 896, 896, 384, 0, 0, 0], [1000, 1016, 1016, 896, 992, 896, 384, 0, 0, 0], [984, 1016, 1016, 832, 832, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_104.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_105.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_106.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_107.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo026_excludes (r := [1008, 976, 992, 976, 896, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_109.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_110.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_111.excludes order after

theorem typed_original_dispositions_36_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock36.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock36.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock36.extract 112 120).toList = [[984, 1016, 1000, 832, 832, 960, 0, 768, 0, 0], [984, 1000, 1008, 832, 832, 960, 0, 768, 0, 0], [384, 992, 992, 992, 992, 896, 896, 0, 0, 0], [944, 944, 976, 976, 896, 896, 384, 0, 0, 0], [944, 944, 976, 992, 896, 896, 384, 0, 0, 0], [944, 944, 976, 960, 896, 896, 384, 0, 0, 0], [944, 944, 960, 960, 896, 896, 384, 0, 0, 0], [384, 1016, 1016, 992, 992, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_112.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0101_excludes (r := [984, 1000, 1008, 832, 832, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_114.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_115.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0126_excludes (r := [944, 944, 976, 992, 896, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_117.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_118.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_119.excludes order after

theorem typed_original_dispositions_36_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock36.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock36.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock36.extract 120 128).toList = [[1020, 1020, 384, 992, 992, 896, 896, 0, 0, 0], [992, 1016, 1016, 384, 992, 896, 896, 0, 0, 0], [944, 976, 992, 976, 896, 896, 384, 0, 0, 0], [944, 976, 992, 960, 896, 896, 384, 0, 0, 0], [896, 992, 992, 992, 992, 896, 384, 0, 0, 0], [896, 992, 992, 992, 960, 896, 384, 0, 0, 0], [896, 992, 992, 960, 960, 896, 384, 0, 0, 0], [896, 1016, 1016, 992, 992, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_120.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_121.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo026_excludes (r := [944, 976, 992, 976, 896, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_123.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_124.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_125.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_126.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_127.excludes order after

#print axioms typed_original_dispositions_36_096
#print axioms typed_original_dispositions_36_104
#print axioms typed_original_dispositions_36_112
#print axioms typed_original_dispositions_36_120
end FiniteTopology.R865TenTargetReplay
