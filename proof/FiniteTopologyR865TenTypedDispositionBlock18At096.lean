module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0076
public import FiniteTopologyR865OriginalTenGeometricDonors0164
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0744
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0716
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0180
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors018_038
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors011_020
public import FiniteTopologyR865OriginalTenGeometricDonors0068
public import FiniteTopologyR865OriginalTenGeometricDonors1052
public import FiniteTopologyR865OriginalTenGeometricDonors0824
public import FiniteTopologyR865OriginalTenGeometricDonors1056
public import FiniteTopologyR865TenOriginalFirstTwoWindow0117
public import FiniteTopologyR865OriginalTenGeometricDonors0072
public import FiniteTopologyR865OriginalTenGeometricDonors0004
public import FiniteTopologyR865OriginalTenGeometricDonors0664
public import FiniteTopologyR865TenOriginalFirstTwoWindow0059
public import FiniteTopologyR865TenOriginalFirstTwoWindow0060
public import FiniteTopologyR865OriginalTenGeometricDonors0628
public import FiniteTopologyR865OriginalTenGeometricDonors0776
public import FiniteTopologyR865OriginalTenGeometricDonors0276
public import FiniteTopologyR865OriginalTenGeometricDonors0368
public import FiniteTopologyR865OriginalTenGeometricDonors0232
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0044
public import FiniteTopologyR865TenOriginalFirstTwoWindow0102
public import FiniteTopologyR865OriginalTenGeometricDonors0952
public import FiniteTopologyR865OriginalTenGeometricDonors0168
public import FiniteTopologyR865TenOriginalFirstTwoWindow0115

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_18_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock18.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock18.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock18.extract 96 104).toList = [[432, 560, 976, 976, 0, 0, 896, 0, 0, 0], [432, 560, 976, 992, 0, 0, 896, 0, 0, 0], [200, 1008, 1016, 0, 960, 768, 0, 0, 0, 0], [200, 1016, 1016, 0, 960, 768, 0, 0, 0, 0], [208, 768, 1008, 1008, 0, 960, 0, 0, 0, 0], [816, 112, 1008, 1008, 0, 0, 0, 768, 0, 0], [816, 112, 1008, 944, 0, 0, 0, 768, 0, 0], [816, 112, 1008, 976, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original018_096.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_097.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original018_098.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original018_099.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original018_100.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst018_101.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_102.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst018_103.first_cover_on_original order) after

theorem typed_original_dispositions_18_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock18.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock18.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock18.extract 104 112).toList = [[816, 112, 1008, 912, 0, 0, 0, 768, 0, 0], [816, 112, 1008, 960, 0, 0, 0, 768, 0, 0], [816, 112, 944, 976, 0, 0, 0, 768, 0, 0], [816, 112, 944, 960, 0, 0, 0, 768, 0, 0], [816, 112, 976, 976, 0, 0, 0, 768, 0, 0], [816, 112, 976, 912, 0, 0, 0, 768, 0, 0], [816, 112, 976, 992, 0, 0, 0, 768, 0, 0], [816, 112, 976, 928, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_104.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_105.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_106.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_107.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_108.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0117_excludes (r := [816, 112, 976, 912, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_110.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_111.first_cover order) after

theorem typed_original_dispositions_18_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock18.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock18.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock18.extract 112 120).toList = [[816, 112, 976, 960, 0, 0, 0, 768, 0, 0], [816, 112, 912, 960, 0, 0, 0, 768, 0, 0], [816, 112, 960, 960, 0, 0, 0, 768, 0, 0], [456, 1008, 1016, 0, 704, 768, 0, 0, 0, 0], [456, 1016, 1016, 0, 704, 768, 0, 0, 0, 0], [432, 528, 1008, 1008, 0, 0, 896, 0, 0, 0], [432, 528, 1008, 976, 0, 0, 896, 0, 0, 0], [432, 528, 1008, 992, 0, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_112.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0059_excludes (r := [816, 112, 912, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0060_excludes (r := [816, 112, 960, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_115.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_116.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_117.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_118.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_119.first_cover order) after

theorem typed_original_dispositions_18_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock18.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock18.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock18.extract 120 128).toList = [[432, 528, 976, 992, 0, 0, 896, 0, 0, 0], [432, 528, 992, 992, 0, 0, 896, 0, 0, 0], [368, 560, 1008, 1008, 0, 0, 0, 768, 0, 0], [368, 560, 1008, 944, 0, 0, 0, 768, 0, 0], [368, 560, 1008, 976, 0, 0, 0, 768, 0, 0], [368, 560, 1008, 912, 0, 0, 0, 768, 0, 0], [368, 560, 1008, 960, 0, 0, 0, 768, 0, 0], [368, 560, 944, 976, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original018_120.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0102_excludes (r := [432, 528, 992, 992, 0, 0, 896, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_122.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_123.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_124.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_125.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_126.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0115_excludes (r := [368, 560, 944, 976, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_18_096
#print axioms typed_original_dispositions_18_104
#print axioms typed_original_dispositions_18_112
#print axioms typed_original_dispositions_18_120
end FiniteTopology.R865TenTargetReplay
