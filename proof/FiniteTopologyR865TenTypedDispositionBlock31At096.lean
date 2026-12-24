module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors0588
public import FiniteTopologyR865OriginalTenGeometricDonors0208
public import FiniteTopologyR865TenOriginalFirstTwoWindow0100
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1576
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors031_100
public import FiniteTopologyR865TenSplitMixed031_101Terminal
public import FiniteTopologyR865TenOriginalFirstTwoWindow0078
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1560
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1540
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1348
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1264
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0856
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors025_025
public import FiniteTopologyR865TenSplitMixed031_109Terminal
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors031_110
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors026_047
public import FiniteTopologyR865OriginalTenGeometricDonors1724
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0164
public import FiniteTopologyR865TenOriginalFirstTwoWindow0069
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1588
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors031_117
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1620
public import FiniteTopologyR865TenOriginalFirstTwoWindow0042
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1536
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1420
public import FiniteTopologyR865TenOriginalFirstTwoWindow0065
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1520
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1296
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1472
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1240

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_31_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock31.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock31.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock31.extract 96 104).toList = [[1020, 1020, 0, 0, 0, 0, 768, 768, 0, 0], [768, 1016, 1016, 0, 0, 0, 0, 768, 0, 0], [1020, 1020, 896, 896, 896, 896, 896, 0, 0, 0], [896, 1016, 1016, 896, 896, 896, 896, 0, 0, 0], [896, 896, 1008, 1008, 896, 896, 896, 0, 0, 0], [896, 896, 896, 992, 992, 896, 896, 0, 0, 0], [1020, 1020, 896, 896, 896, 896, 384, 0, 0, 0], [384, 1016, 1016, 896, 896, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric031_096.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric031_097.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0100_excludes (r := [1020, 1020, 896, 896, 896, 896, 896, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_099.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst031_100.first_cover_on_original order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed031_101.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0078_excludes (r := [1020, 1020, 896, 896, 896, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_103.excludes order after

theorem typed_original_dispositions_31_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock31.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock31.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock31.extract 104 112).toList = [[896, 1016, 1016, 896, 896, 896, 384, 0, 0, 0], [896, 384, 1008, 1008, 896, 896, 896, 0, 0, 0], [896, 896, 1008, 1008, 896, 896, 384, 0, 0, 0], [896, 896, 384, 992, 992, 896, 896, 0, 0, 0], [896, 896, 896, 992, 992, 896, 384, 0, 0, 0], [832, 832, 832, 832, 960, 960, 0, 768, 0, 0], [1016, 1016, 1016, 896, 896, 896, 896, 0, 0, 0], [1016, 1016, 952, 896, 896, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_104.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_105.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_106.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_107.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst031_108.first_cover_on_original order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed031_109.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst031_110.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst031_111.first_cover_on_original order) after

theorem typed_original_dispositions_31_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock31.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock31.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock31.extract 112 120).toList = [[1016, 1016, 920, 896, 896, 896, 896, 0, 0, 0], [1016, 952, 984, 896, 896, 896, 896, 0, 0, 0], [1016, 952, 968, 896, 896, 896, 896, 0, 0, 0], [1016, 920, 992, 896, 896, 896, 896, 0, 0, 0], [896, 1008, 1008, 1008, 896, 896, 896, 0, 0, 0], [896, 1008, 1008, 944, 896, 896, 896, 0, 0, 0], [952, 984, 1000, 896, 896, 896, 896, 0, 0, 0], [952, 984, 992, 896, 896, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric031_112.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_113.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0069_excludes (r := [1016, 952, 968, 896, 896, 896, 896, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_115.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst031_116.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst031_117.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_118.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0042_excludes (r := [952, 984, 992, 896, 896, 896, 896, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_31_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock31.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock31.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock31.extract 120 128).toList = [[896, 1008, 944, 976, 896, 896, 896, 0, 0, 0], [896, 896, 992, 992, 992, 896, 896, 0, 0, 0], [896, 944, 976, 992, 896, 896, 896, 0, 0, 0], [1020, 1020, 896, 896, 896, 384, 384, 0, 0, 0], [384, 1016, 1016, 896, 896, 896, 384, 0, 0, 0], [384, 384, 1008, 1008, 896, 896, 896, 0, 0, 0], [896, 1016, 1016, 896, 896, 384, 384, 0, 0, 0], [896, 384, 1008, 1008, 896, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_120.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst031_121.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_122.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0065_excludes (r := [1020, 1020, 896, 896, 896, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_124.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_125.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_126.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_127.excludes order after

#print axioms typed_original_dispositions_31_096
#print axioms typed_original_dispositions_31_104
#print axioms typed_original_dispositions_31_112
#print axioms typed_original_dispositions_31_120
end FiniteTopology.R865TenTargetReplay
