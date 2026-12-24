module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors1224
public import FiniteTopologyR865OriginalTenGeometricDonors1228
public import FiniteTopologyR865OriginalTenGeometricDonors0388
public import FiniteTopologyR865OriginalTenGeometricDonors0392
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0108
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0156
public import FiniteTopologyR865TenOriginalFirstTwoWindow0033
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1292
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1296
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0928
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1168
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0728
public import FiniteTopologyR865OriginalTenGeometricDonors1028
public import FiniteTopologyR865OriginalTenGeometricDonors0724
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0460
public import FiniteTopologyR865OriginalTenGeometricDonors0804
public import FiniteTopologyR865OriginalTenGeometricDonors0468
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0400
public import FiniteTopologyR865OriginalTenGeometricDonors0552
public import FiniteTopologyR865OriginalTenGeometricDonors0972
public import FiniteTopologyR865OriginalTenGeometricDonors0196
public import FiniteTopologyR865TenOriginalFirstTwoWindow0078
public import FiniteTopologyR865OriginalTenGeometricDonors0116
public import FiniteTopologyR865TenOriginalFirstTwoWindow0117

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_29_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock29.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock29.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock29.extract 64 72).toList = [[864, 800, 992, 992, 928, 0, 0, 768, 0, 0], [864, 800, 992, 992, 960, 0, 0, 768, 0, 0], [864, 800, 992, 928, 928, 0, 0, 768, 0, 0], [864, 800, 992, 928, 960, 0, 0, 768, 0, 0], [864, 800, 992, 960, 960, 0, 0, 768, 0, 0], [864, 800, 928, 928, 960, 0, 0, 768, 0, 0], [864, 800, 928, 960, 960, 0, 0, 768, 0, 0], [864, 800, 960, 960, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_064.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_065.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_066.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_067.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_068.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_069.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_070.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_071.excludes order after

theorem typed_original_dispositions_29_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock29.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock29.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock29.extract 72 80).toList = [[1020, 1020, 960, 448, 576, 192, 0, 0, 0, 0], [192, 1016, 1016, 960, 448, 576, 0, 0, 0, 0], [576, 1016, 1016, 960, 448, 192, 0, 0, 0, 0], [576, 192, 1008, 1008, 960, 448, 0, 0, 0, 0], [448, 1016, 1016, 960, 576, 192, 0, 0, 0, 0], [448, 192, 1008, 1008, 960, 576, 0, 0, 0, 0], [448, 576, 1008, 1008, 960, 192, 0, 0, 0, 0], [960, 1016, 1016, 448, 576, 192, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0033_excludes (r := [1020, 1020, 960, 448, 576, 192, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_073.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_074.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_075.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_076.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_077.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_078.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_079.first_cover order) after

theorem typed_original_dispositions_29_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock29.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock29.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock29.extract 80 88).toList = [[960, 192, 1008, 1008, 448, 576, 0, 0, 0, 0], [912, 144, 992, 992, 0, 896, 384, 0, 0, 0], [912, 144, 992, 1008, 0, 896, 384, 0, 0, 0], [912, 144, 1008, 1008, 0, 896, 384, 0, 0, 0], [928, 160, 384, 992, 992, 0, 896, 0, 0, 0], [912, 400, 992, 992, 0, 640, 384, 0, 0, 0], [912, 400, 992, 1008, 0, 640, 384, 0, 0, 0], [912, 400, 1008, 1008, 0, 640, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_080.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_081.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_082.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_083.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_084.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_085.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_086.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_087.first_cover order) after

theorem typed_original_dispositions_29_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock29.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock29.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock29.extract 88 96).toList = [[864, 352, 288, 992, 992, 0, 0, 768, 0, 0], [864, 352, 288, 992, 928, 0, 0, 768, 0, 0], [864, 352, 288, 992, 960, 0, 0, 768, 0, 0], [864, 352, 288, 928, 928, 0, 0, 768, 0, 0], [864, 352, 288, 928, 960, 0, 0, 768, 0, 0], [864, 352, 288, 960, 960, 0, 0, 768, 0, 0], [864, 800, 320, 992, 992, 0, 0, 768, 0, 0], [864, 800, 320, 992, 928, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_088.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_089.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_090.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0078_excludes (r := [864, 352, 288, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_092.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0117_excludes (r := [864, 352, 288, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_094.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_095.first_cover order) after

#print axioms typed_original_dispositions_29_064
#print axioms typed_original_dispositions_29_072
#print axioms typed_original_dispositions_29_080
#print axioms typed_original_dispositions_29_088
end FiniteTopology.R865TenTargetReplay
