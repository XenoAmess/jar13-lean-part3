module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0828
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0136
public import FiniteTopologyR865TenOriginalFirstTwoWindow0032
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1288
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1152
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0612
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0708
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0556
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0532
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0572
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0060
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0100
public import FiniteTopologyR865OriginalTenGeometricDonors0932
public import FiniteTopologyR865OriginalTenGeometricDonors1096
public import FiniteTopologyR865TenOriginalFirstTwoWindow0114
public import FiniteTopologyR865TenOriginalFirstTwoWindow0074
public import FiniteTopologyR865OriginalTenGeometricDonors1640
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors007_083
public import FiniteTopologyR865OriginalTenGeometricDonors0856
public import FiniteTopologyR865OriginalTenGeometricDonors0348
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1308
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1224
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0444
public import FiniteTopologyR865OriginalTenGeometricDonors0688
public import FiniteTopologyR865OriginalTenGeometricDonors1496
public import FiniteTopologyR865OriginalTenGeometricDonors0248
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1228
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0792

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_07_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock07.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock07.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock07.extract 64 72).toList = [[448, 448, 1008, 1008, 704, 832, 0, 0, 0, 0], [416, 672, 416, 992, 992, 0, 896, 0, 0, 0], [1020, 1020, 448, 704, 832, 192, 0, 0, 0, 0], [192, 1016, 1016, 448, 704, 832, 0, 0, 0, 0], [832, 1016, 1016, 448, 704, 192, 0, 0, 0, 0], [832, 192, 1008, 1008, 448, 704, 0, 0, 0, 0], [704, 1016, 1016, 448, 832, 192, 0, 0, 0, 0], [704, 192, 1008, 1008, 448, 832, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_064.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_065.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0032_excludes (r := [1020, 1020, 448, 704, 832, 192, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_067.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_068.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_069.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_070.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_071.excludes order after

theorem typed_original_dispositions_07_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock07.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock07.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock07.extract 72 80).toList = [[400, 656, 992, 992, 0, 896, 384, 0, 0, 0], [400, 656, 992, 1008, 0, 896, 384, 0, 0, 0], [400, 656, 1008, 1008, 0, 896, 384, 0, 0, 0], [416, 672, 384, 992, 992, 0, 896, 0, 0, 0], [448, 704, 1008, 1008, 832, 192, 0, 0, 0, 0], [416, 672, 160, 992, 992, 0, 896, 0, 0, 0], [800, 832, 352, 992, 992, 0, 0, 768, 0, 0], [800, 832, 352, 992, 928, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_072.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_073.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_074.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_075.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_076.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_077.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_078.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_079.first_cover order) after

theorem typed_original_dispositions_07_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock07.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock07.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock07.extract 80 88).toList = [[800, 832, 352, 928, 928, 0, 0, 768, 0, 0], [800, 832, 352, 928, 960, 0, 0, 768, 0, 0], [1020, 1020, 448, 704, 832, 896, 0, 0, 0, 0], [896, 1016, 1016, 448, 704, 832, 0, 0, 0, 0], [832, 896, 1008, 1008, 448, 704, 0, 0, 0, 0], [416, 672, 800, 992, 992, 0, 896, 0, 0, 0], [1020, 1020, 448, 704, 832, 384, 0, 0, 0, 0], [384, 1016, 1016, 448, 704, 832, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0114_excludes (r := [800, 832, 352, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0074_excludes (r := [800, 832, 352, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_082.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst007_083.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_084.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_085.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0032_excludes (r := [1020, 1020, 448, 704, 832, 384, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_087.excludes order after

theorem typed_original_dispositions_07_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock07.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock07.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock07.extract 88 96).toList = [[832, 1016, 1016, 448, 704, 384, 0, 0, 0, 0], [832, 384, 1008, 1008, 448, 704, 0, 0, 0, 0], [400, 656, 992, 992, 0, 896, 768, 0, 0, 0], [400, 656, 992, 1008, 0, 896, 768, 0, 0, 0], [400, 656, 1008, 1008, 0, 896, 768, 0, 0, 0], [416, 672, 768, 992, 992, 0, 896, 0, 0, 0], [448, 1016, 1016, 704, 832, 384, 0, 0, 0, 0], [448, 384, 1008, 1008, 704, 832, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_088.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_089.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_090.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_091.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_092.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_093.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_094.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_095.excludes order after

#print axioms typed_original_dispositions_07_064
#print axioms typed_original_dispositions_07_072
#print axioms typed_original_dispositions_07_080
#print axioms typed_original_dispositions_07_088
end FiniteTopology.R865TenTargetReplay
