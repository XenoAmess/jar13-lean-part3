module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenSplitMixed009_096Terminal
public import FiniteTopologyR865TenSplitMixed009_097Terminal
public import FiniteTopologyR865TenSplitMixed009_098Terminal
public import FiniteTopologyR865TenSplitMixed009_099Terminal
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors009_100
public import FiniteTopologyR865OriginalTenGeometricDonors0936
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors019_050
public import FiniteTopologyR865OriginalTenGeometricDonors1716
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors003_081
public import FiniteTopologyR865TenSplitMixed009_106Terminal
public import FiniteTopologyR865TenSplitMixed009_107Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors1684
public import FiniteTopologyR865OriginalTenGeometricDonors1436
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors034_007
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors009_087
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors009_112
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors003_109
public import FiniteTopologyR865TenSplitMixed009_115Terminal
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors009_090
public import FiniteTopologyR865OriginalTenGeometricDonors1320
public import FiniteTopologyR865OriginalTenGeometricDonors1632
public import FiniteTopologyR865OriginalTenGeometricDonors1392
public import FiniteTopologyR865OriginalTenGeometricDonors1352
public import FiniteTopologyR865OriginalTenGeometricDonors1240
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors011_002
public import FiniteTopologyR865TenSplitMixed009_125Terminal
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors009_126
public import FiniteTopologyR865OriginalTenGeometricDonors0352

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_09_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock09.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock09.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock09.extract 96 104).toList = [[880, 880, 1008, 944, 0, 0, 0, 768, 0, 0], [880, 880, 1008, 912, 0, 0, 0, 768, 0, 0], [880, 880, 944, 944, 0, 0, 0, 768, 0, 0], [880, 880, 944, 976, 0, 0, 0, 768, 0, 0], [880, 880, 944, 912, 0, 0, 0, 768, 0, 0], [880, 880, 944, 960, 0, 0, 0, 768, 0, 0], [880, 880, 912, 912, 0, 0, 0, 768, 0, 0], [880, 880, 912, 928, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed009_096.verified_original_disposition
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed009_097.verified_original_disposition
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed009_098.verified_original_disposition
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed009_099.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst009_100.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric009_101.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst009_102.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst009_103.first_cover_on_original order) after

theorem typed_original_dispositions_09_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock09.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock09.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock09.extract 104 112).toList = [[1016, 1016, 1016, 992, 992, 0, 0, 0, 0, 0], [968, 1008, 1016, 0, 960, 960, 0, 0, 0, 0], [968, 1016, 1016, 0, 960, 960, 0, 0, 0, 0], [976, 960, 1008, 1008, 0, 960, 0, 0, 0, 0], [1020, 1020, 992, 480, 736, 0, 0, 0, 0, 0], [736, 1016, 1016, 992, 480, 0, 0, 0, 0, 0], [992, 1016, 1016, 480, 736, 0, 0, 0, 0, 0], [976, 464, 1008, 1008, 0, 960, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric009_104.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst009_105.first_cover_on_original order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed009_106.verified_original_disposition
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed009_107.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric009_108.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric009_109.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst009_110.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst009_111.first_cover_on_original order) after

theorem typed_original_dispositions_09_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock09.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock09.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock09.extract 112 120).toList = [[968, 1008, 1016, 0, 960, 448, 0, 0, 0, 0], [968, 1016, 1016, 0, 960, 448, 0, 0, 0, 0], [976, 448, 1008, 1008, 0, 960, 0, 0, 0, 0], [944, 912, 1008, 1008, 0, 0, 896, 0, 0, 0], [944, 912, 1008, 976, 0, 0, 896, 0, 0, 0], [944, 912, 1008, 992, 0, 0, 896, 0, 0, 0], [944, 912, 976, 992, 0, 0, 896, 0, 0, 0], [944, 912, 992, 992, 0, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst009_112.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst009_113.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst009_114.first_cover_on_original order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed009_115.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst009_116.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst009_117.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric009_118.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric009_119.first_cover order) after

theorem typed_original_dispositions_09_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock09.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock09.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock09.extract 120 128).toList = [[1020, 1020, 992, 480, 608, 0, 0, 0, 0, 0], [608, 1016, 1016, 992, 480, 0, 0, 0, 0, 0], [480, 1016, 1016, 992, 608, 0, 0, 0, 0, 0], [992, 1016, 1016, 480, 608, 0, 0, 0, 0, 0], [976, 208, 1008, 1008, 0, 960, 0, 0, 0, 0], [944, 432, 1008, 1008, 0, 0, 896, 0, 0, 0], [944, 432, 1008, 976, 0, 0, 896, 0, 0, 0], [944, 432, 976, 976, 0, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric009_120.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric009_121.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric009_122.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric009_123.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst009_124.first_cover_on_original order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed009_125.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst009_126.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric009_127.first_cover order) after

#print axioms typed_original_dispositions_09_096
#print axioms typed_original_dispositions_09_104
#print axioms typed_original_dispositions_09_112
#print axioms typed_original_dispositions_09_120
end FiniteTopology.R865TenTargetReplay
