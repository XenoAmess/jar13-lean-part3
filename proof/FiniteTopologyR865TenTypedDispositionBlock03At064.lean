module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors002_080
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors003_065
public import FiniteTopologyR865OriginalTenGeometricDonors1312
public import FiniteTopologyR865OriginalTenGeometricDonors1556
public import FiniteTopologyR865OriginalTenGeometricDonors1380
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors024_020
public import FiniteTopologyR865OriginalTenGeometricDonors1084
public import FiniteTopologyR865OriginalTenGeometricDonors0844
public import FiniteTopologyR865OriginalTenGeometricDonors0424
public import FiniteTopologyR865OriginalTenGeometricDonors0928
public import FiniteTopologyR865TenOriginalFirstTwoWindow0107
public import FiniteTopologyR865TenOriginalFirstTwoWindow0111
public import FiniteTopologyR865TenOriginalFirstTwoWindow0021
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0676
public import FiniteTopologyR865OriginalTenGeometricDonors0984
public import FiniteTopologyR865OriginalTenGeometricDonors0312
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors003_081
public import FiniteTopologyR865OriginalTenGeometricDonors1616
public import FiniteTopologyR865OriginalTenGeometricDonors1468
public import FiniteTopologyR865OriginalTenGeometricDonors1524
public import FiniteTopologyR865OriginalTenGeometricDonors1424
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors031_117
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors032_031
public import FiniteTopologyR865OriginalTenGeometricDonors1504
public import FiniteTopologyR865OriginalTenGeometricDonors1620
public import FiniteTopologyR865OriginalTenGeometricDonors1304
public import FiniteTopologyR865OriginalTenGeometricDonors1488
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors003_094
public import FiniteTopologyR865OriginalTenGeometricDonors1252

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_03_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock03.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock03.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock03.extract 64 72).toList = [[896, 1016, 1016, 0, 896, 896, 896, 0, 0, 0], [896, 896, 1008, 1008, 0, 896, 896, 0, 0, 0], [896, 896, 896, 992, 992, 0, 896, 0, 0, 0], [1020, 1020, 0, 896, 896, 896, 384, 0, 0, 0], [384, 1016, 1016, 0, 896, 896, 896, 0, 0, 0], [896, 1016, 1016, 0, 896, 896, 384, 0, 0, 0], [896, 384, 1008, 1008, 0, 896, 896, 0, 0, 0], [896, 896, 1008, 1008, 0, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst003_064.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst003_065.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_066.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_067.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_068.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst003_069.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_070.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_071.first_cover order) after

theorem typed_original_dispositions_03_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock03.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock03.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock03.extract 72 80).toList = [[896, 896, 384, 992, 992, 0, 896, 0, 0, 0], [800, 800, 800, 992, 992, 0, 0, 768, 0, 0], [800, 800, 800, 992, 960, 0, 0, 768, 0, 0], [800, 800, 800, 960, 960, 0, 0, 768, 0, 0], [136, 1008, 1016, 0, 896, 896, 896, 0, 0, 0], [136, 1016, 1016, 0, 896, 896, 896, 0, 0, 0], [896, 144, 992, 1008, 0, 896, 896, 0, 0, 0], [896, 144, 1008, 1008, 0, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_072.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_073.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0107_excludes (r := [800, 800, 800, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0111_excludes (r := [800, 800, 800, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0021_excludes (r := [136, 1008, 1016, 0, 896, 896, 896, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_077.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_078.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_079.first_cover order) after

theorem typed_original_dispositions_03_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock03.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock03.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock03.extract 80 88).toList = [[896, 896, 160, 992, 992, 0, 896, 0, 0, 0], [1008, 1016, 1016, 0, 896, 896, 896, 0, 0, 0], [1008, 1016, 952, 0, 896, 896, 896, 0, 0, 0], [1008, 1016, 920, 0, 896, 896, 896, 0, 0, 0], [1008, 952, 984, 0, 896, 896, 896, 0, 0, 0], [1008, 952, 968, 0, 896, 896, 896, 0, 0, 0], [1016, 1016, 1016, 0, 896, 896, 896, 0, 0, 0], [1016, 1016, 944, 0, 896, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_080.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst003_081.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_082.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_083.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_084.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_085.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst003_086.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_087.first_cover order) after

theorem typed_original_dispositions_03_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock03.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock03.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock03.extract 88 96).toList = [[1016, 1016, 952, 0, 896, 896, 896, 0, 0, 0], [1016, 1016, 920, 0, 896, 896, 896, 0, 0, 0], [1016, 944, 984, 0, 896, 896, 896, 0, 0, 0], [1016, 944, 968, 0, 896, 896, 896, 0, 0, 0], [1016, 952, 984, 0, 896, 896, 896, 0, 0, 0], [1016, 952, 968, 0, 896, 896, 896, 0, 0, 0], [896, 992, 1008, 1008, 0, 896, 896, 0, 0, 0], [896, 992, 1008, 944, 0, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst003_088.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_089.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_090.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_091.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_092.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_093.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst003_094.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_095.first_cover order) after

#print axioms typed_original_dispositions_03_064
#print axioms typed_original_dispositions_03_072
#print axioms typed_original_dispositions_03_080
#print axioms typed_original_dispositions_03_088
end FiniteTopology.R865TenTargetReplay
