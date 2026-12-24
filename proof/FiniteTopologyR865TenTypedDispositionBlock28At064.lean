module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors1308
public import FiniteTopologyR865OriginalTenGeometricDonors1144
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0552
public import FiniteTopologyR865OriginalTenGeometricDonors0796
public import FiniteTopologyR865OriginalTenGeometricDonors1544
public import FiniteTopologyR865OriginalTenGeometricDonors0384
public import FiniteTopologyR865TenSplitMixed028_070Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors0964
public import FiniteTopologyR865TenOriginalFirstTwoWindow0109
public import FiniteTopologyR865OriginalTenGeometricDonors1660
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors028_075
public import FiniteTopologyR865OriginalTenGeometricDonors1280
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors023_044
public import FiniteTopologyR865OriginalTenGeometricDonors1576
public import FiniteTopologyR865OriginalTenGeometricDonors1224
public import FiniteTopologyR865TenOriginalFirstTwoWindow0041
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1476
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1344
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1032
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1348
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0960
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0784
public import FiniteTopologyR865OriginalTenGeometricDonors0892
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0608
public import FiniteTopologyR865OriginalTenGeometricDonors0388
public import FiniteTopologyR865OriginalTenGeometricDonors0716
public import FiniteTopologyR865TenSplitMixed028_095Terminal

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_28_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock28.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock28.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock28.extract 64 72).toList = [[960, 1016, 1016, 448, 704, 192, 0, 0, 0, 0], [960, 192, 1008, 1008, 448, 704, 0, 0, 0, 0], [912, 400, 992, 992, 0, 896, 384, 0, 0, 0], [912, 400, 992, 1008, 0, 896, 384, 0, 0, 0], [912, 400, 1008, 1008, 0, 896, 384, 0, 0, 0], [928, 416, 384, 992, 992, 0, 896, 0, 0, 0], [864, 800, 832, 992, 992, 0, 0, 768, 0, 0], [864, 800, 832, 992, 928, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_064.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_065.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_066.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_067.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_068.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_069.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed028_070.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_071.first_cover order) after

theorem typed_original_dispositions_28_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock28.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock28.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock28.extract 72 80).toList = [[864, 800, 832, 928, 928, 0, 0, 768, 0, 0], [864, 800, 832, 928, 960, 0, 0, 768, 0, 0], [1020, 1020, 960, 448, 704, 832, 0, 0, 0, 0], [832, 1016, 1016, 960, 448, 704, 0, 0, 0, 0], [704, 832, 1008, 1008, 960, 448, 0, 0, 0, 0], [960, 1016, 1016, 448, 704, 832, 0, 0, 0, 0], [960, 832, 1008, 1008, 448, 704, 0, 0, 0, 0], [928, 416, 672, 992, 992, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0109_excludes (r := [864, 800, 832, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0109_excludes (r := [864, 800, 832, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_074.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst028_075.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_076.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst028_077.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_078.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_079.first_cover order) after

theorem typed_original_dispositions_28_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock28.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock28.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock28.extract 80 88).toList = [[1020, 1020, 960, 448, 704, 320, 0, 0, 0, 0], [320, 1016, 1016, 960, 448, 704, 0, 0, 0, 0], [704, 1016, 1016, 960, 448, 320, 0, 0, 0, 0], [704, 320, 1008, 1008, 960, 448, 0, 0, 0, 0], [448, 1016, 1016, 960, 704, 320, 0, 0, 0, 0], [448, 320, 1008, 1008, 960, 704, 0, 0, 0, 0], [448, 704, 1008, 1008, 960, 320, 0, 0, 0, 0], [960, 1016, 1016, 448, 704, 320, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0041_excludes (r := [1020, 1020, 960, 448, 704, 320, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_081.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_082.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_083.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_084.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_085.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_086.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_087.first_cover order) after

theorem typed_original_dispositions_28_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock28.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock28.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock28.extract 88 96).toList = [[960, 320, 1008, 1008, 448, 704, 0, 0, 0, 0], [912, 400, 992, 992, 0, 896, 640, 0, 0, 0], [912, 400, 992, 1008, 0, 896, 640, 0, 0, 0], [912, 400, 1008, 1008, 0, 896, 640, 0, 0, 0], [928, 416, 640, 992, 992, 0, 896, 0, 0, 0], [960, 448, 1008, 1008, 704, 320, 0, 0, 0, 0], [928, 416, 160, 992, 992, 0, 896, 0, 0, 0], [864, 800, 352, 992, 992, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_088.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_089.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_090.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_091.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_092.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_093.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_094.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed028_095.verified_original_disposition

#print axioms typed_original_dispositions_28_064
#print axioms typed_original_dispositions_28_072
#print axioms typed_original_dispositions_28_080
#print axioms typed_original_dispositions_28_088
end FiniteTopology.R865TenTargetReplay
