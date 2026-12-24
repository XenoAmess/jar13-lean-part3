module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0892
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1280
public import FiniteTopologyR865TenOriginalFirstTwoWindow0014
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0676
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors002_080
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1088
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1140
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1016
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1324
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0972
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0620
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0704
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0756
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0496
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0492
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0328
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0864
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0428
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0612
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0300
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0080
public import FiniteTopologyR865OriginalTenGeometricDonors0840
public import FiniteTopologyR865OriginalTenGeometricDonors0844
public import FiniteTopologyR865OriginalTenGeometricDonors1084
public import FiniteTopologyR865OriginalTenGeometricDonors0736
public import FiniteTopologyR865OriginalTenGeometricDonors0680
public import FiniteTopologyR865OriginalTenGeometricDonors0596

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_01_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock01.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock01.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock01.extract 96 104).toList = [[768, 992, 1008, 816, 0, 768, 768, 768, 0, 0], [880, 952, 984, 0, 768, 768, 768, 768, 0, 0], [880, 952, 968, 0, 768, 768, 768, 768, 0, 0], [768, 992, 880, 944, 0, 768, 768, 768, 0, 0], [768, 992, 880, 912, 0, 768, 768, 768, 0, 0], [768, 1008, 1008, 1008, 0, 768, 768, 768, 0, 0], [768, 1008, 1008, 864, 0, 768, 768, 768, 0, 0], [768, 1008, 1008, 880, 0, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_096.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_097.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0014_excludes (r := [880, 952, 968, 0, 768, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_099.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_100.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst001_101.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_102.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_103.excludes order after

theorem typed_original_dispositions_01_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock01.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock01.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock01.extract 104 112).toList = [[768, 1008, 1008, 816, 0, 768, 768, 768, 0, 0], [888, 952, 984, 0, 768, 768, 768, 768, 0, 0], [888, 952, 960, 0, 768, 768, 768, 768, 0, 0], [888, 952, 968, 0, 768, 768, 768, 768, 0, 0], [768, 1008, 864, 944, 0, 768, 768, 768, 0, 0], [768, 1008, 864, 912, 0, 768, 768, 768, 0, 0], [768, 1008, 880, 944, 0, 768, 768, 768, 0, 0], [768, 1008, 880, 912, 0, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_104.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_105.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0014_excludes (r := [888, 952, 960, 0, 768, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_107.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_108.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_109.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_110.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_111.excludes order after

theorem typed_original_dispositions_01_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock01.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock01.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock01.extract 112 120).toList = [[768, 768, 960, 992, 992, 0, 768, 768, 0, 0], [768, 768, 960, 992, 864, 0, 768, 768, 0, 0], [768, 864, 944, 976, 0, 768, 768, 768, 0, 0], [768, 768, 960, 864, 928, 0, 768, 768, 0, 0], [768, 768, 992, 992, 992, 0, 768, 768, 0, 0], [768, 768, 992, 992, 864, 0, 768, 768, 0, 0], [768, 880, 944, 976, 0, 768, 768, 768, 0, 0], [768, 768, 992, 864, 928, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_112.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_113.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_114.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_115.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_116.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_117.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_118.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_119.excludes order after

theorem typed_original_dispositions_01_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock01.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock01.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock01.extract 120 128).toList = [[768, 768, 768, 960, 960, 960, 0, 768, 0, 0], [992, 992, 944, 976, 0, 384, 640, 0, 0, 0], [992, 1008, 944, 976, 0, 384, 640, 0, 0, 0], [992, 1008, 944, 960, 0, 384, 640, 0, 0, 0], [992, 944, 944, 960, 0, 384, 640, 0, 0, 0], [992, 944, 976, 944, 0, 384, 640, 0, 0, 0], [992, 944, 976, 928, 0, 384, 640, 0, 0, 0], [992, 944, 976, 432, 0, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_120.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric001_121.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric001_122.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric001_123.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric001_124.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric001_125.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric001_126.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric001_127.first_cover order) after

#print axioms typed_original_dispositions_01_096
#print axioms typed_original_dispositions_01_104
#print axioms typed_original_dispositions_01_112
#print axioms typed_original_dispositions_01_120
end FiniteTopology.R865TenTargetReplay
