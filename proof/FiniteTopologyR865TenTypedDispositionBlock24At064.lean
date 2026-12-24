module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0424
public import FiniteTopologyR865OriginalTenGeometricDonors1216
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0052
public import FiniteTopologyR865TenOriginalFirstTwoWindow0127
public import FiniteTopologyR865OriginalTenGeometricDonors1136
public import FiniteTopologyR865OriginalTenGeometricDonors0112
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0012
public import FiniteTopologyR865OriginalTenGeometricDonors1056
public import FiniteTopologyR865OriginalTenGeometricDonors0884
public import FiniteTopologyR865TenOriginalFirstTwoWindow0088
public import FiniteTopologyR865OriginalTenGeometricDonors0176
public import FiniteTopologyR865TenOriginalFirstTwoWindow0098
public import FiniteTopologyR865TenOriginalFirstTwoWindow0060
public import FiniteTopologyR865OriginalTenGeometricDonors0888
public import FiniteTopologyR865TenOriginalFirstTwoWindow0061
public import FiniteTopologyR865TenOriginalFirstTwoWindow0064
public import FiniteTopologyR865OriginalTenGeometricDonors0180
public import FiniteTopologyR865TenOriginalFirstTwoWindow0039
public import FiniteTopologyR865TenOriginalFirstTwoWindow0054
public import FiniteTopologyR865OriginalTenGeometricDonors0080
public import FiniteTopologyR865TenOriginalFirstTwoWindow0122
public import FiniteTopologyR865TenOriginalFirstTwoWindow0069
public import FiniteTopologyR865TenOriginalFirstTwoWindow0055
public import FiniteTopologyR865TenOriginalFirstTwoWindow0095
public import FiniteTopologyR865OriginalTenImmediateOrdTwo016
public import FiniteTopologyR865OriginalTenGeometricDonors0792
public import FiniteTopologyR865OriginalTenGeometricDonors0636
public import FiniteTopologyR865TenOriginalFirstTwoWindow0001

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_24_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock24.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock24.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock24.extract 64 72).toList = [[152, 1000, 1008, 0, 0, 896, 768, 0, 0, 0], [176, 768, 1008, 1008, 0, 0, 896, 0, 0, 0], [176, 768, 1008, 976, 0, 0, 896, 0, 0, 0], [176, 768, 976, 992, 0, 0, 896, 0, 0, 0], [784, 112, 1008, 1008, 0, 0, 0, 768, 0, 0], [784, 112, 1008, 944, 0, 0, 0, 768, 0, 0], [784, 112, 1008, 912, 0, 0, 0, 768, 0, 0], [784, 112, 1008, 992, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original024_064.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_065.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original024_066.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0127_excludes (r := [176, 768, 976, 992, 0, 0, 896, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_068.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_069.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original024_070.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_071.first_cover order) after

theorem typed_original_dispositions_24_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock24.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock24.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock24.extract 72 80).toList = [[784, 112, 1008, 928, 0, 0, 0, 768, 0, 0], [784, 112, 944, 976, 0, 0, 0, 768, 0, 0], [784, 112, 944, 992, 0, 0, 0, 768, 0, 0], [784, 112, 944, 960, 0, 0, 0, 768, 0, 0], [784, 112, 912, 992, 0, 0, 0, 768, 0, 0], [784, 112, 992, 992, 0, 0, 0, 768, 0, 0], [784, 112, 992, 928, 0, 0, 0, 768, 0, 0], [784, 112, 928, 960, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_072.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0088_excludes (r := [784, 112, 944, 976, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_074.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0098_excludes (r := [784, 112, 944, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0060_excludes (r := [784, 112, 912, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_077.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0061_excludes (r := [784, 112, 992, 928, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0064_excludes (r := [784, 112, 928, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_24_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock24.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock24.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock24.extract 80 88).toList = [[304, 592, 1008, 1008, 0, 0, 0, 768, 0, 0], [304, 592, 1008, 944, 0, 0, 0, 768, 0, 0], [304, 592, 1008, 912, 0, 0, 0, 768, 0, 0], [304, 592, 1008, 992, 0, 0, 0, 768, 0, 0], [304, 592, 1008, 928, 0, 0, 0, 768, 0, 0], [304, 592, 944, 976, 0, 0, 0, 768, 0, 0], [304, 592, 944, 992, 0, 0, 0, 768, 0, 0], [304, 592, 944, 960, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_080.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0039_excludes (r := [304, 592, 1008, 944, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0054_excludes (r := [304, 592, 1008, 912, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_083.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0088_excludes (r := [304, 592, 1008, 928, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0122_excludes (r := [304, 592, 944, 976, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0088_excludes (r := [304, 592, 944, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0061_excludes (r := [304, 592, 944, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_24_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock24.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock24.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock24.extract 88 96).toList = [[304, 592, 912, 992, 0, 0, 0, 768, 0, 0], [304, 592, 992, 992, 0, 0, 0, 768, 0, 0], [304, 592, 992, 928, 0, 0, 0, 768, 0, 0], [304, 592, 928, 960, 0, 0, 0, 768, 0, 0], [1016, 1000, 1008, 224, 800, 0, 0, 0, 0, 0], [280, 1016, 1016, 0, 0, 0, 768, 768, 0, 0], [280, 1016, 1000, 0, 0, 0, 768, 768, 0, 0], [280, 1016, 992, 0, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0069_excludes (r := [304, 592, 912, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0055_excludes (r := [304, 592, 992, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0095_excludes (r := [304, 592, 992, 928, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo016_excludes (r := [304, 592, 928, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_092.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_093.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_094.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0001_excludes (r := [280, 1016, 992, 0, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_24_064
#print axioms typed_original_dispositions_24_072
#print axioms typed_original_dispositions_24_080
#print axioms typed_original_dispositions_24_088
end FiniteTopology.R865TenTargetReplay
