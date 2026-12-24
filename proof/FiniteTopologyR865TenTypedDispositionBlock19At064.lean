module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors0876
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors009_112
public import FiniteTopologyR865OriginalTenGeometricDonors1188
public import FiniteTopologyR865OriginalTenGeometricDonors0780
public import FiniteTopologyR865TenSplitMixed019_069Terminal
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors017_021
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors011_046
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors018_081
public import FiniteTopologyR865OriginalTenGeometricDonors0372
public import FiniteTopologyR865OriginalTenGeometricDonors1276
public import FiniteTopologyR865OriginalTenGeometricDonors1328
public import FiniteTopologyR865OriginalTenGeometricDonors0328
public import FiniteTopologyR865OriginalTenGeometricDonors0280
public import FiniteTopologyR865OriginalTenGeometricDonors0448
public import FiniteTopologyR865OriginalTenGeometricDonors0416
public import FiniteTopologyR865OriginalTenGeometricDonors0236
public import FiniteTopologyR865OriginalTenGeometricDonors0284
public import FiniteTopologyR865OriginalTenGeometricDonors1216
public import FiniteTopologyR865TenOriginalFirstTwoWindow0126
public import FiniteTopologyR865OriginalTenGeometricDonors0496
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors010_120
public import FiniteTopologyR865OriginalTenGeometricDonors0704
public import FiniteTopologyR865OriginalTenGeometricDonors0628

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_19_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock19.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock19.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock19.extract 64 72).toList = [[1008, 984, 1000, 0, 960, 192, 0, 0, 0, 0], [1016, 1016, 1000, 0, 960, 192, 0, 0, 0, 0], [1016, 1016, 992, 0, 960, 192, 0, 0, 0, 0], [1016, 984, 1000, 0, 960, 192, 0, 0, 0, 0], [1016, 984, 992, 0, 960, 192, 0, 0, 0, 0], [816, 1008, 1008, 1008, 0, 0, 0, 768, 0, 0], [816, 1008, 1008, 944, 0, 0, 0, 768, 0, 0], [816, 1008, 1008, 976, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_064.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst019_065.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_066.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_067.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_068.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed019_069.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst019_070.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst019_071.first_cover_on_original order) after

theorem typed_original_dispositions_19_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock19.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock19.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock19.extract 72 80).toList = [[816, 1008, 1008, 912, 0, 0, 0, 768, 0, 0], [816, 1008, 1008, 960, 0, 0, 0, 768, 0, 0], [816, 1008, 944, 976, 0, 0, 0, 768, 0, 0], [816, 1008, 944, 960, 0, 0, 0, 768, 0, 0], [816, 1008, 976, 976, 0, 0, 0, 768, 0, 0], [816, 1008, 976, 912, 0, 0, 0, 768, 0, 0], [816, 1008, 976, 992, 0, 0, 0, 768, 0, 0], [816, 1008, 976, 928, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst019_072.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst019_073.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_074.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_075.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_076.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_077.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_078.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_079.first_cover order) after

theorem typed_original_dispositions_19_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock19.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock19.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock19.extract 80 88).toList = [[816, 1008, 976, 960, 0, 0, 0, 768, 0, 0], [816, 1008, 912, 960, 0, 0, 0, 768, 0, 0], [816, 1008, 960, 960, 0, 0, 0, 768, 0, 0], [816, 944, 976, 976, 0, 0, 0, 768, 0, 0], [816, 944, 976, 992, 0, 0, 0, 768, 0, 0], [816, 944, 976, 960, 0, 0, 0, 768, 0, 0], [816, 944, 960, 960, 0, 0, 0, 768, 0, 0], [816, 976, 976, 928, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_080.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_081.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_082.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_083.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_084.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_085.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_086.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_087.first_cover order) after

theorem typed_original_dispositions_19_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock19.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock19.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock19.extract 88 96).toList = [[816, 976, 992, 976, 0, 0, 0, 768, 0, 0], [816, 976, 992, 912, 0, 0, 0, 768, 0, 0], [816, 976, 992, 960, 0, 0, 0, 768, 0, 0], [816, 976, 928, 960, 0, 0, 0, 768, 0, 0], [312, 960, 1016, 0, 0, 0, 768, 768, 0, 0], [312, 1016, 1016, 0, 0, 0, 768, 768, 0, 0], [312, 1016, 984, 0, 0, 0, 768, 768, 0, 0], [312, 1016, 968, 0, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_088.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_089.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_090.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0126_excludes (r := [816, 976, 928, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_092.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst019_093.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_094.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_095.first_cover order) after

#print axioms typed_original_dispositions_19_064
#print axioms typed_original_dispositions_19_072
#print axioms typed_original_dispositions_19_080
#print axioms typed_original_dispositions_19_088
end FiniteTopology.R865TenTargetReplay
