module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0028
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1608
public import FiniteTopologyR865OriginalTenGeometricDonors1556
public import FiniteTopologyR865OriginalTenGeometricDonors1272
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0176
public import FiniteTopologyR865OriginalTenGeometricDonors1736
public import FiniteTopologyR865OriginalTenGeometricDonors1720
public import FiniteTopologyR865OriginalTenGeometricDonors1620
public import FiniteTopologyR865OriginalTenGeometricDonors1184
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0232
public import FiniteTopologyR865TenOriginalFirstTwoWindow0039
public import FiniteTopologyR865OriginalTenGeometricDonors1588
public import FiniteTopologyR865OriginalTenGeometricDonors1440
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1632
public import FiniteTopologyR865OriginalTenGeometricDonors1672
public import FiniteTopologyR865OriginalTenGeometricDonors1244
public import FiniteTopologyR865OriginalTenGeometricDonors1652
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors011_088
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors010_120
public import FiniteTopologyR865OriginalTenGeometricDonors1580
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors016_116
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors009_112
public import FiniteTopologyR865OriginalTenGeometricDonors0672
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors011_036
public import FiniteTopologyR865OriginalTenGeometricDonors1324
public import FiniteTopologyR865OriginalTenGeometricDonors1212
public import FiniteTopologyR865OriginalTenGeometricDonors1356
public import FiniteTopologyR865OriginalTenGeometricDonors0624
public import FiniteTopologyR865OriginalTenGeometricDonors1508
public import FiniteTopologyR865OriginalTenGeometricDonors1012

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_16_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock16.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock16.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock16.extract 96 104).toList = [[1020, 1020, 800, 992, 960, 0, 0, 768, 0, 0], [960, 1016, 1016, 800, 992, 0, 0, 768, 0, 0], [992, 1016, 1016, 800, 960, 0, 0, 768, 0, 0], [784, 976, 1008, 1008, 0, 960, 0, 768, 0, 0], [800, 928, 928, 960, 960, 0, 0, 768, 0, 0], [1020, 1020, 0, 832, 960, 960, 0, 768, 0, 0], [832, 1016, 1016, 0, 960, 960, 0, 768, 0, 0], [960, 1016, 1016, 0, 832, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_096.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_097.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_098.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_099.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_100.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_101.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_102.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_103.first_cover order) after

theorem typed_original_dispositions_16_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock16.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock16.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock16.extract 104 112).toList = [[832, 960, 1008, 1008, 0, 960, 0, 768, 0, 0], [800, 928, 960, 960, 960, 0, 0, 768, 0, 0], [904, 1008, 1016, 0, 832, 960, 0, 768, 0, 0], [904, 1016, 1016, 0, 832, 960, 0, 768, 0, 0], [832, 912, 1008, 1008, 0, 960, 0, 768, 0, 0], [776, 1008, 1016, 0, 960, 960, 0, 768, 0, 0], [776, 1016, 1016, 0, 960, 960, 0, 768, 0, 0], [784, 960, 1008, 1008, 0, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_104.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_105.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0039_excludes (r := [904, 1008, 1016, 0, 832, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_107.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_108.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_109.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_110.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_111.first_cover order) after

theorem typed_original_dispositions_16_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock16.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock16.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock16.extract 112 120).toList = [[1020, 1020, 0, 960, 960, 960, 0, 0, 0, 0], [960, 1016, 1016, 0, 960, 960, 0, 0, 0, 0], [960, 960, 1008, 1008, 0, 960, 0, 0, 0, 0], [1020, 1020, 0, 960, 960, 448, 0, 0, 0, 0], [448, 1016, 1016, 0, 960, 960, 0, 0, 0, 0], [960, 1016, 1016, 0, 960, 448, 0, 0, 0, 0], [960, 448, 1008, 1008, 0, 960, 0, 0, 0, 0], [912, 912, 1008, 1008, 0, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_112.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst016_113.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst016_114.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_115.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst016_116.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst016_117.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_118.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst016_119.first_cover_on_original order) after

theorem typed_original_dispositions_16_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock16.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock16.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock16.extract 120 128).toList = [[912, 912, 1008, 992, 0, 0, 896, 0, 0, 0], [912, 912, 992, 992, 0, 0, 896, 0, 0, 0], [200, 1008, 1016, 0, 960, 960, 0, 0, 0, 0], [200, 1016, 1016, 0, 960, 960, 0, 0, 0, 0], [960, 208, 1008, 1008, 0, 960, 0, 0, 0, 0], [1020, 1020, 0, 960, 960, 192, 0, 0, 0, 0], [192, 1016, 1016, 0, 960, 960, 0, 0, 0, 0], [960, 1016, 1016, 0, 960, 192, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_120.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_121.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_122.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst016_123.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_124.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_125.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_126.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_127.first_cover order) after

#print axioms typed_original_dispositions_16_096
#print axioms typed_original_dispositions_16_104
#print axioms typed_original_dispositions_16_112
#print axioms typed_original_dispositions_16_120
end FiniteTopology.R865TenTargetReplay
