module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors0144
public import FiniteTopologyR865OriginalTenGeometricDonors0044
public import FiniteTopologyR865TenOriginalFirstTwoWindow0048
public import FiniteTopologyR865TenOriginalFirstTwoWindow0033
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1156
public import FiniteTopologyR865OriginalTenGeometricDonors1064
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors009_126
public import FiniteTopologyR865OriginalTenGeometricDonors0352
public import FiniteTopologyR865OriginalTenGeometricDonors0312
public import FiniteTopologyR865OriginalTenGeometricDonors0252
public import FiniteTopologyR865OriginalTenGeometricDonors0768
public import FiniteTopologyR865OriginalTenGeometricDonors0572
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors010_044
public import FiniteTopologyR865OriginalTenGeometricDonors0220
public import FiniteTopologyR865TenSplitMixed010_081Terminal
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors010_082
public import FiniteTopologyR865OriginalTenGeometricDonors0148
public import FiniteTopologyR865OriginalTenGeometricDonors0256
public import FiniteTopologyR865OriginalTenGeometricDonors0096
public import FiniteTopologyR865TenOriginalFirstTwoWindow0082
public import FiniteTopologyR865TenOriginalFirstTwoWindow0027

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_10_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock10.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock10.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock10.extract 64 72).toList = [[880, 784, 992, 992, 0, 0, 0, 768, 0, 0], [880, 784, 992, 928, 0, 0, 0, 768, 0, 0], [880, 784, 928, 960, 0, 0, 0, 768, 0, 0], [1020, 1020, 992, 224, 800, 0, 0, 0, 0, 0], [800, 1016, 1016, 992, 224, 0, 0, 0, 0, 0], [992, 1016, 1016, 224, 800, 0, 0, 0, 0, 0], [944, 176, 1008, 1008, 0, 0, 896, 0, 0, 0], [944, 176, 1008, 976, 0, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_064.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_065.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0048_excludes (r := [880, 784, 928, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0033_excludes (r := [1020, 1020, 992, 224, 800, 0, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original010_068.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_069.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_070.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_071.first_cover order) after

theorem typed_original_dispositions_10_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock10.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock10.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock10.extract 72 80).toList = [[944, 176, 976, 976, 0, 0, 896, 0, 0, 0], [944, 176, 976, 992, 0, 0, 896, 0, 0, 0], [968, 1008, 1016, 0, 448, 576, 0, 0, 0, 0], [968, 1016, 1016, 0, 448, 576, 0, 0, 0, 0], [944, 144, 1008, 1008, 0, 0, 896, 0, 0, 0], [944, 144, 1008, 976, 0, 0, 896, 0, 0, 0], [944, 144, 1008, 992, 0, 0, 896, 0, 0, 0], [944, 144, 976, 992, 0, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_072.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_073.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_074.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_075.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_076.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_077.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_078.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_079.first_cover order) after

theorem typed_original_dispositions_10_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock10.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock10.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock10.extract 80 88).toList = [[944, 144, 992, 992, 0, 0, 896, 0, 0, 0], [880, 304, 1008, 1008, 0, 0, 0, 768, 0, 0], [880, 304, 1008, 944, 0, 0, 0, 768, 0, 0], [880, 304, 1008, 976, 0, 0, 0, 768, 0, 0], [880, 304, 1008, 912, 0, 0, 0, 768, 0, 0], [880, 304, 1008, 960, 0, 0, 0, 768, 0, 0], [880, 304, 944, 976, 0, 0, 0, 768, 0, 0], [880, 304, 944, 960, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_080.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed010_081.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_082.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_083.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_084.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_085.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_086.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_087.first_cover order) after

theorem typed_original_dispositions_10_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock10.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock10.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock10.extract 88 96).toList = [[880, 304, 976, 976, 0, 0, 0, 768, 0, 0], [880, 304, 976, 912, 0, 0, 0, 768, 0, 0], [880, 304, 976, 992, 0, 0, 0, 768, 0, 0], [880, 304, 976, 928, 0, 0, 0, 768, 0, 0], [880, 304, 976, 960, 0, 0, 0, 768, 0, 0], [880, 304, 912, 960, 0, 0, 0, 768, 0, 0], [880, 304, 960, 960, 0, 0, 0, 768, 0, 0], [1020, 1020, 992, 224, 768, 0, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_088.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_089.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_090.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_091.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_092.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0082_excludes (r := [880, 304, 912, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0082_excludes (r := [880, 304, 960, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0027_excludes (r := [1020, 1020, 992, 224, 768, 0, 0, 0, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_10_064
#print axioms typed_original_dispositions_10_072
#print axioms typed_original_dispositions_10_080
#print axioms typed_original_dispositions_10_088
end FiniteTopology.R865TenTargetReplay
