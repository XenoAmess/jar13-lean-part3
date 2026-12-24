module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors006_064
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0528
public import FiniteTopologyR865OriginalTenGeometricDonors1532
public import FiniteTopologyR865OriginalTenGeometricDonors0484
public import FiniteTopologyR865OriginalTenGeometricDonors0932
public import FiniteTopologyR865TenOriginalFirstTwoWindow0069
public import FiniteTopologyR865TenOriginalFirstTwoWindow0108
public import FiniteTopologyR865TenOriginalFirstTwoWindow0072
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1188
public import FiniteTopologyR865OriginalTenGeometricDonors1348
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0680
public import FiniteTopologyR865OriginalTenGeometricDonors1092
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0532
public import FiniteTopologyR865OriginalTenGeometricDonors1496
public import FiniteTopologyR865OriginalTenGeometricDonors0428
public import FiniteTopologyR865TenOriginalFirstTwoWindow0106
public import FiniteTopologyR865OriginalTenGeometricDonors0852
public import FiniteTopologyR865TenOriginalFirstTwoWindow0112
public import FiniteTopologyR865TenOriginalFirstTwoWindow0073
public import FiniteTopologyR865TenOriginalFirstTwoWindow0032
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1360
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1224
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0792
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0816
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0756
public import FiniteTopologyR865OriginalTenGeometricDonors0992
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0512
public import FiniteTopologyR865OriginalTenGeometricDonors0488
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0556

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_06_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock06.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock06.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock06.extract 64 72).toList = [[400, 384, 1008, 1008, 0, 896, 896, 0, 0, 0], [400, 896, 992, 1008, 0, 896, 384, 0, 0, 0], [400, 896, 1008, 1008, 0, 896, 384, 0, 0, 0], [416, 896, 384, 992, 992, 0, 896, 0, 0, 0], [800, 832, 800, 992, 992, 0, 0, 768, 0, 0], [800, 832, 800, 992, 928, 0, 0, 768, 0, 0], [800, 832, 800, 992, 960, 0, 0, 768, 0, 0], [800, 832, 800, 928, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst006_064.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_065.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_066.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_067.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_068.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0069_excludes (r := [800, 832, 800, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0108_excludes (r := [800, 832, 800, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0072_excludes (r := [800, 832, 800, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_06_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock06.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock06.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock06.extract 72 80).toList = [[800, 832, 800, 960, 960, 0, 0, 768, 0, 0], [392, 1008, 1016, 0, 896, 896, 640, 0, 0, 0], [392, 1016, 1016, 0, 896, 896, 640, 0, 0, 0], [400, 640, 992, 1008, 0, 896, 896, 0, 0, 0], [400, 640, 1008, 1008, 0, 896, 896, 0, 0, 0], [400, 896, 992, 1008, 0, 896, 640, 0, 0, 0], [400, 896, 1008, 1008, 0, 896, 640, 0, 0, 0], [416, 896, 640, 992, 992, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0072_excludes (r := [800, 832, 800, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_073.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_074.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_075.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_076.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_077.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_078.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_079.first_cover order) after

theorem typed_original_dispositions_06_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock06.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock06.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock06.extract 80 88).toList = [[800, 352, 800, 992, 992, 0, 0, 768, 0, 0], [800, 352, 800, 992, 928, 0, 0, 768, 0, 0], [800, 352, 800, 992, 960, 0, 0, 768, 0, 0], [800, 352, 800, 928, 960, 0, 0, 768, 0, 0], [800, 352, 800, 960, 960, 0, 0, 768, 0, 0], [1020, 1020, 448, 704, 448, 576, 0, 0, 0, 0], [576, 1016, 1016, 448, 704, 448, 0, 0, 0, 0], [448, 1016, 1016, 448, 704, 576, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_080.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0106_excludes (r := [800, 352, 800, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_082.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0112_excludes (r := [800, 352, 800, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0073_excludes (r := [800, 352, 800, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0032_excludes (r := [1020, 1020, 448, 704, 448, 576, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_086.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_087.excludes order after

theorem typed_original_dispositions_06_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock06.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock06.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock06.extract 88 96).toList = [[448, 576, 1008, 1008, 448, 704, 0, 0, 0, 0], [704, 1016, 1016, 448, 448, 576, 0, 0, 0, 0], [400, 144, 992, 992, 0, 896, 896, 0, 0, 0], [400, 144, 992, 1008, 0, 896, 896, 0, 0, 0], [400, 144, 1008, 1008, 0, 896, 896, 0, 0, 0], [704, 448, 1008, 1008, 448, 576, 0, 0, 0, 0], [416, 896, 160, 992, 992, 0, 896, 0, 0, 0], [400, 400, 992, 992, 0, 896, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_088.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_089.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_090.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_091.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_092.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_093.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_094.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_095.excludes order after

#print axioms typed_original_dispositions_06_064
#print axioms typed_original_dispositions_06_072
#print axioms typed_original_dispositions_06_080
#print axioms typed_original_dispositions_06_088
end FiniteTopology.R865TenTargetReplay
