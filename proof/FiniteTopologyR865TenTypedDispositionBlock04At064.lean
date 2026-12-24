module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors0920
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0708
public import FiniteTopologyR865OriginalTenGeometricDonors0756
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0600
public import FiniteTopologyR865OriginalTenGeometricDonors1680
public import FiniteTopologyR865OriginalTenGeometricDonors1636
public import FiniteTopologyR865OriginalTenGeometricDonors1604
public import FiniteTopologyR865OriginalTenGeometricDonors0988
public import FiniteTopologyR865OriginalTenGeometricDonors1452
public import FiniteTopologyR865OriginalTenGeometricDonors0512
public import FiniteTopologyR865OriginalTenGeometricDonors0684
public import FiniteTopologyR865OriginalTenGeometricDonors1256
public import FiniteTopologyR865OriginalTenGeometricDonors1208
public import FiniteTopologyR865OriginalTenGeometricDonors0348
public import FiniteTopologyR865OriginalTenGeometricDonors1088
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0152
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0072
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0036
public import FiniteTopologyR865TenOriginalFirstTwoWindow0026
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1092
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0468
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0652
public import FiniteTopologyR865OriginalTenGeometricDonors1092
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1020
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0528
public import FiniteTopologyR865OriginalTenGeometricDonors0220
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0288
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0252
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0096

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_04_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock04.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock04.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock04.extract 64 72).toList = [[896, 992, 1008, 976, 0, 896, 384, 0, 0, 0], [896, 992, 1008, 464, 0, 896, 384, 0, 0, 0], [896, 992, 944, 976, 0, 896, 384, 0, 0, 0], [896, 992, 944, 464, 0, 896, 384, 0, 0, 0], [896, 1008, 1008, 1008, 0, 896, 384, 0, 0, 0], [896, 1008, 1008, 944, 0, 896, 384, 0, 0, 0], [896, 1008, 1008, 976, 0, 896, 384, 0, 0, 0], [896, 1008, 1008, 960, 0, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_064.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_065.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_066.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_067.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_068.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_069.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_070.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_071.first_cover order) after

theorem typed_original_dispositions_04_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock04.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock04.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock04.extract 72 80).toList = [[896, 1008, 1008, 464, 0, 896, 384, 0, 0, 0], [896, 1008, 944, 976, 0, 896, 384, 0, 0, 0], [896, 1008, 944, 960, 0, 896, 384, 0, 0, 0], [896, 1008, 944, 464, 0, 896, 384, 0, 0, 0], [896, 384, 992, 992, 992, 0, 896, 0, 0, 0], [800, 800, 992, 992, 992, 0, 0, 768, 0, 0], [800, 800, 992, 992, 928, 0, 0, 768, 0, 0], [800, 800, 992, 992, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_072.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_073.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_074.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_075.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_076.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_077.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_078.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_079.first_cover order) after

theorem typed_original_dispositions_04_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock04.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock04.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock04.extract 80 88).toList = [[800, 800, 992, 928, 960, 0, 0, 768, 0, 0], [800, 800, 992, 960, 960, 0, 0, 768, 0, 0], [800, 800, 928, 960, 960, 0, 0, 768, 0, 0], [800, 800, 960, 960, 960, 0, 0, 768, 0, 0], [1020, 1020, 448, 448, 576, 576, 0, 0, 0, 0], [576, 1016, 1016, 448, 448, 576, 0, 0, 0, 0], [144, 144, 992, 992, 0, 896, 896, 0, 0, 0], [144, 144, 992, 1008, 0, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_080.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_081.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_082.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_083.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0026_excludes (r := [1020, 1020, 448, 448, 576, 576, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_085.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_086.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_087.excludes order after

theorem typed_original_dispositions_04_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock04.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock04.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock04.extract 88 96).toList = [[144, 144, 1008, 1008, 0, 896, 896, 0, 0, 0], [448, 1016, 1016, 448, 576, 576, 0, 0, 0, 0], [448, 576, 1008, 1008, 448, 576, 0, 0, 0, 0], [896, 160, 160, 992, 992, 0, 896, 0, 0, 0], [304, 304, 960, 960, 0, 0, 768, 768, 0, 0], [304, 304, 960, 1008, 0, 0, 768, 768, 0, 0], [304, 304, 960, 976, 0, 0, 768, 768, 0, 0], [304, 304, 1008, 1008, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_088.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_089.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_090.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_091.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_092.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_093.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_094.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_095.first_cover order) after

#print axioms typed_original_dispositions_04_064
#print axioms typed_original_dispositions_04_072
#print axioms typed_original_dispositions_04_080
#print axioms typed_original_dispositions_04_088
end FiniteTopology.R865TenTargetReplay
