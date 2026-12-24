module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors025_026
public import FiniteTopologyR865OriginalTenGeometricDonors0288
public import FiniteTopologyR865TenOriginalFirstTwoWindow0054
public import FiniteTopologyR865TenOriginalFirstTwoWindow0122
public import FiniteTopologyR865OriginalTenGeometricDonors1476
public import FiniteTopologyR865OriginalTenGeometricDonors1016
public import FiniteTopologyR865OriginalTenGeometricDonors0456
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0080
public import FiniteTopologyR865TenOriginalFirstTwoWindow0126
public import FiniteTopologyR865OriginalTenGeometricDonors0704
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0460
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0052
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors019_039
public import FiniteTopologyR865OriginalTenGeometricDonors0112
public import FiniteTopologyR865OriginalTenGeometricDonors0328
public import FiniteTopologyR865TenOriginalFirstTwoWindow0043
public import FiniteTopologyR865OriginalTenGeometricDonors0952
public import FiniteTopologyR865TenOriginalFirstTwoWindow0094
public import FiniteTopologyR865TenOriginalFirstTwoWindow0016
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0564
public import FiniteTopologyR865OriginalTenGeometricDonors0540
public import FiniteTopologyR865OriginalTenGeometricDonors0460
public import FiniteTopologyR865TenOriginalFirstTwoWindow0103
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0028
public import FiniteTopologyR865OriginalTenGeometricDonors0172
public import FiniteTopologyR865TenOriginalFirstTwoWindow0077
public import FiniteTopologyR865TenOriginalFirstTwoWindow0087
public import FiniteTopologyR865TenOriginalFirstTwoWindow0030

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_23_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock23.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock23.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock23.extract 64 72).toList = [[784, 800, 1008, 1008, 0, 0, 0, 768, 0, 0], [784, 800, 1008, 976, 0, 0, 0, 768, 0, 0], [784, 800, 1008, 960, 0, 0, 0, 768, 0, 0], [784, 800, 976, 992, 0, 0, 0, 768, 0, 0], [1020, 1020, 0, 448, 704, 832, 0, 0, 0, 0], [832, 1016, 1016, 0, 448, 704, 0, 0, 0, 0], [400, 656, 1008, 1008, 0, 0, 896, 0, 0, 0], [400, 656, 1008, 992, 0, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst023_064.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_065.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0054_excludes (r := [784, 800, 1008, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0122_excludes (r := [784, 800, 976, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_068.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_069.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_070.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_071.excludes order after

theorem typed_original_dispositions_23_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock23.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock23.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock23.extract 72 80).toList = [[400, 656, 992, 992, 0, 0, 896, 0, 0, 0], [392, 1016, 1016, 0, 0, 896, 640, 0, 0, 0], [392, 1016, 1008, 0, 0, 896, 640, 0, 0, 0], [400, 640, 1008, 1008, 0, 0, 896, 0, 0, 0], [400, 640, 1008, 992, 0, 0, 896, 0, 0, 0], [784, 304, 1008, 1008, 0, 0, 0, 768, 0, 0], [784, 304, 1008, 976, 0, 0, 0, 768, 0, 0], [784, 304, 1008, 992, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0126_excludes (r := [400, 656, 992, 992, 0, 0, 896, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_073.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_074.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_075.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_076.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst023_077.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_078.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_079.first_cover order) after

theorem typed_original_dispositions_23_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock23.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock23.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock23.extract 80 88).toList = [[784, 304, 1008, 960, 0, 0, 0, 768, 0, 0], [784, 304, 976, 992, 0, 0, 0, 768, 0, 0], [784, 304, 992, 992, 0, 0, 0, 768, 0, 0], [784, 304, 992, 960, 0, 0, 0, 768, 0, 0], [1020, 1020, 0, 448, 704, 768, 0, 0, 0, 0], [768, 1016, 1016, 0, 448, 704, 0, 0, 0, 0], [704, 1016, 1016, 0, 448, 768, 0, 0, 0, 0], [400, 528, 1008, 1008, 0, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0122_excludes (r := [784, 304, 1008, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0043_excludes (r := [784, 304, 976, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_082.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0094_excludes (r := [784, 304, 992, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0016_excludes (r := [1020, 1020, 0, 448, 704, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_085.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_086.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_087.first_cover order) after

theorem typed_original_dispositions_23_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock23.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock23.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock23.extract 88 96).toList = [[400, 528, 1008, 992, 0, 0, 896, 0, 0, 0], [400, 528, 992, 992, 0, 0, 896, 0, 0, 0], [304, 560, 1008, 1008, 0, 0, 0, 768, 0, 0], [304, 560, 1008, 976, 0, 0, 0, 768, 0, 0], [304, 560, 1008, 960, 0, 0, 0, 768, 0, 0], [304, 560, 976, 976, 0, 0, 0, 768, 0, 0], [304, 560, 976, 992, 0, 0, 0, 768, 0, 0], [304, 560, 976, 960, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0103_excludes (r := [400, 528, 1008, 992, 0, 0, 896, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_089.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_090.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0077_excludes (r := [304, 560, 1008, 976, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0087_excludes (r := [304, 560, 1008, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0087_excludes (r := [304, 560, 976, 976, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0054_excludes (r := [304, 560, 976, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0030_excludes (r := [304, 560, 976, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_23_064
#print axioms typed_original_dispositions_23_072
#print axioms typed_original_dispositions_23_080
#print axioms typed_original_dispositions_23_088
end FiniteTopology.R865TenTargetReplay
