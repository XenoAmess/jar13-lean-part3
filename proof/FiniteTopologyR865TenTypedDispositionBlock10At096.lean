module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1120
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0944
public import FiniteTopologyR865OriginalTenGeometricDonors0692
public import FiniteTopologyR865OriginalTenGeometricDonors0356
public import FiniteTopologyR865OriginalTenGeometricDonors0224
public import FiniteTopologyR865OriginalTenGeometricDonors0148
public import FiniteTopologyR865TenSplitMixed010_103Terminal
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors010_082
public import FiniteTopologyR865OriginalTenGeometricDonors0152
public import FiniteTopologyR865OriginalTenGeometricDonors0816
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors006_064
public import FiniteTopologyR865OriginalTenGeometricDonors0748
public import FiniteTopologyR865OriginalTenGeometricDonors0044
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0012
public import FiniteTopologyR865OriginalTenGeometricDonors0860
public import FiniteTopologyR865OriginalTenGeometricDonors1508
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors003_109
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors011_002
public import FiniteTopologyR865OriginalTenGeometricDonors0740
public import FiniteTopologyR865OriginalTenGeometricDonors0520
public import FiniteTopologyR865OriginalTenGeometricDonors0668
public import FiniteTopologyR865OriginalTenGeometricDonors0576
public import FiniteTopologyR865TenSplitMixed010_119Terminal
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors010_120
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors010_121
public import FiniteTopologyR865OriginalTenGeometricDonors0604
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors010_057
public import FiniteTopologyR865OriginalTenGeometricDonors0100

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_10_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock10.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock10.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock10.extract 96 104).toList = [[768, 1016, 1016, 992, 224, 0, 0, 0, 0, 0], [224, 1016, 1016, 992, 768, 0, 0, 0, 0, 0], [992, 1016, 1016, 224, 768, 0, 0, 0, 0, 0], [944, 48, 1008, 1008, 0, 0, 896, 0, 0, 0], [944, 48, 1008, 976, 0, 0, 896, 0, 0, 0], [944, 48, 976, 976, 0, 0, 896, 0, 0, 0], [944, 48, 976, 992, 0, 0, 896, 0, 0, 0], [880, 112, 1008, 1008, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original010_096.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original010_097.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_098.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_099.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_100.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_101.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_102.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed010_103.verified_original_disposition

theorem typed_original_dispositions_10_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock10.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock10.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock10.extract 104 112).toList = [[880, 112, 1008, 944, 0, 0, 0, 768, 0, 0], [880, 112, 1008, 912, 0, 0, 0, 768, 0, 0], [880, 112, 944, 944, 0, 0, 0, 768, 0, 0], [880, 112, 944, 976, 0, 0, 0, 768, 0, 0], [880, 112, 944, 912, 0, 0, 0, 768, 0, 0], [880, 112, 944, 960, 0, 0, 0, 768, 0, 0], [880, 112, 912, 912, 0, 0, 0, 768, 0, 0], [880, 112, 912, 928, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_104.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_105.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_106.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_107.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_108.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_109.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original010_110.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_111.first_cover order) after

theorem typed_original_dispositions_10_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock10.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock10.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock10.extract 112 120).toList = [[1016, 1016, 1008, 992, 224, 0, 0, 0, 0, 0], [944, 1008, 1008, 1008, 0, 0, 896, 0, 0, 0], [944, 1008, 1008, 976, 0, 0, 896, 0, 0, 0], [944, 1008, 976, 976, 0, 0, 896, 0, 0, 0], [944, 1008, 976, 992, 0, 0, 896, 0, 0, 0], [944, 976, 992, 976, 0, 0, 896, 0, 0, 0], [824, 960, 1016, 0, 0, 0, 768, 768, 0, 0], [824, 1016, 1016, 0, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_112.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_113.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_114.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_115.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_116.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_117.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_118.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed010_119.verified_original_disposition

theorem typed_original_dispositions_10_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock10.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock10.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock10.extract 120 128).toList = [[824, 1016, 984, 0, 0, 0, 768, 768, 0, 0], [824, 1016, 968, 0, 0, 0, 768, 768, 0, 0], [824, 984, 1000, 0, 0, 0, 768, 768, 0, 0], [824, 984, 992, 0, 0, 0, 768, 768, 0, 0], [880, 768, 1008, 1008, 0, 0, 0, 768, 0, 0], [880, 768, 1008, 944, 0, 0, 0, 768, 0, 0], [880, 768, 1008, 912, 0, 0, 0, 768, 0, 0], [880, 768, 944, 976, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_120.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_121.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_122.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_123.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_124.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_125.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_126.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_127.first_cover order) after

#print axioms typed_original_dispositions_10_096
#print axioms typed_original_dispositions_10_104
#print axioms typed_original_dispositions_10_112
#print axioms typed_original_dispositions_10_120
end FiniteTopology.R865TenTargetReplay
