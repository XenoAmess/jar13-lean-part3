module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors0064
public import FiniteTopologyR865TenOriginalFirstTwoWindow0066
public import FiniteTopologyR865TenOriginalFirstTwoWindow0051
public import FiniteTopologyR865OriginalTenGeometricDonors1052
public import FiniteTopologyR865TenOriginalFirstTwoWindow0085
public import FiniteTopologyR865TenOriginalFirstTwoWindow0028
public import FiniteTopologyR865TenOriginalFirstTwoWindow0093
public import FiniteTopologyR865OriginalTenGeometricDonors0776
public import FiniteTopologyR865OriginalTenGeometricDonors1540
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0560
public import FiniteTopologyR865OriginalTenGeometricDonors0276
public import FiniteTopologyR865OriginalTenGeometricDonors0232
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0128
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors018_038
public import FiniteTopologyR865OriginalTenGeometricDonors0164
public import FiniteTopologyR865OriginalTenGeometricDonors0108
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors018_081
public import FiniteTopologyR865OriginalTenGeometricDonors0068
public import FiniteTopologyR865TenOriginalFirstTwoWindow0052
public import FiniteTopologyR865TenOriginalFirstTwoWindow0121
public import FiniteTopologyR865TenOriginalFirstTwoWindow0068
public import FiniteTopologyR865TenOriginalFirstTwoWindow0027
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1016
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0284
public import FiniteTopologyR865OriginalTenGeometricDonors0744
public import FiniteTopologyR865OriginalTenGeometricDonors0368
public import FiniteTopologyR865OriginalTenGeometricDonors0324

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_18_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock18.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock18.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock18.extract 64 72).toList = [[816, 336, 976, 992, 0, 0, 0, 768, 0, 0], [816, 336, 976, 928, 0, 0, 0, 768, 0, 0], [816, 336, 912, 992, 0, 0, 0, 768, 0, 0], [816, 336, 992, 992, 0, 0, 0, 768, 0, 0], [816, 336, 992, 928, 0, 0, 0, 768, 0, 0], [816, 336, 992, 960, 0, 0, 0, 768, 0, 0], [816, 336, 928, 960, 0, 0, 0, 768, 0, 0], [408, 992, 1016, 0, 0, 896, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_064.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0066_excludes (r := [816, 336, 976, 928, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0051_excludes (r := [816, 336, 912, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_067.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0085_excludes (r := [816, 336, 992, 928, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0028_excludes (r := [816, 336, 992, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0093_excludes (r := [816, 336, 928, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_071.first_cover order) after

theorem typed_original_dispositions_18_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock18.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock18.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock18.extract 72 80).toList = [[408, 1016, 1016, 0, 0, 896, 640, 0, 0, 0], [408, 1016, 1000, 0, 0, 896, 640, 0, 0, 0], [408, 1000, 1008, 0, 0, 896, 640, 0, 0, 0], [432, 640, 1008, 1008, 0, 0, 896, 0, 0, 0], [432, 640, 1008, 976, 0, 0, 896, 0, 0, 0], [432, 640, 976, 992, 0, 0, 896, 0, 0, 0], [368, 784, 1008, 1008, 0, 0, 0, 768, 0, 0], [368, 784, 1008, 944, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_072.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_073.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original018_074.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_075.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_076.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original018_077.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst018_078.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_079.first_cover order) after

theorem typed_original_dispositions_18_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock18.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock18.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock18.extract 80 88).toList = [[368, 784, 1008, 912, 0, 0, 0, 768, 0, 0], [368, 784, 1008, 992, 0, 0, 0, 768, 0, 0], [368, 784, 1008, 928, 0, 0, 0, 768, 0, 0], [368, 784, 944, 976, 0, 0, 0, 768, 0, 0], [368, 784, 944, 992, 0, 0, 0, 768, 0, 0], [368, 784, 944, 960, 0, 0, 0, 768, 0, 0], [368, 784, 912, 992, 0, 0, 0, 768, 0, 0], [368, 784, 992, 992, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_080.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst018_081.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_082.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_083.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_084.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0052_excludes (r := [368, 784, 944, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0121_excludes (r := [368, 784, 912, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_087.first_cover order) after

theorem typed_original_dispositions_18_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock18.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock18.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock18.extract 88 96).toList = [[368, 784, 992, 928, 0, 0, 0, 768, 0, 0], [368, 784, 928, 960, 0, 0, 0, 768, 0, 0], [1020, 1020, 480, 608, 896, 0, 0, 0, 0, 0], [896, 1016, 1016, 480, 608, 0, 0, 0, 0, 0], [208, 784, 1008, 1008, 0, 960, 0, 0, 0, 0], [480, 1016, 1016, 608, 896, 0, 0, 0, 0, 0], [432, 560, 1008, 1008, 0, 0, 896, 0, 0, 0], [432, 560, 1008, 976, 0, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0121_excludes (r := [368, 784, 992, 928, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0068_excludes (r := [368, 784, 928, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0027_excludes (r := [1020, 1020, 480, 608, 896, 0, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original018_091.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original018_092.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_093.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_094.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_095.first_cover order) after

#print axioms typed_original_dispositions_18_064
#print axioms typed_original_dispositions_18_072
#print axioms typed_original_dispositions_18_080
#print axioms typed_original_dispositions_18_088
end FiniteTopology.R865TenTargetReplay
