module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors1356
public import FiniteTopologyR865OriginalTenGeometricDonors1420
public import FiniteTopologyR865OriginalTenGeometricDonors1244
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1076
public import FiniteTopologyR865TenOriginalFirstTwoWindow0012
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0992
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0680
public import FiniteTopologyR865OriginalTenGeometricDonors1004
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0624
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0540
public import FiniteTopologyR865OriginalTenImmediateOrdTwo008
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0644
public import FiniteTopologyR865OriginalTenGeometricDonors0700
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0480
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0288
public import FiniteTopologyR865OriginalTenGeometricDonors0612
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0544
public import FiniteTopologyR865OriginalTenGeometricDonors0524
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0176
public import FiniteTopologyR865OriginalTenGeometricDonors0436
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0308
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0188
public import FiniteTopologyR865OriginalTenGeometricDonors0616
public import FiniteTopologyR865OriginalTenGeometricDonors0672
public import FiniteTopologyR865OriginalTenGeometricDonors0440
public import FiniteTopologyR865OriginalTenGeometricDonors0412
public import FiniteTopologyR865OriginalTenGeometricDonors0528

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_14_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock14.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock14.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock14.extract 64 72).toList = [[1016, 1016, 976, 448, 192, 576, 0, 0, 0, 0], [1016, 984, 1008, 448, 192, 576, 0, 0, 0, 0], [1016, 984, 992, 448, 192, 576, 0, 0, 0, 0], [1016, 984, 864, 448, 192, 576, 0, 0, 0, 0], [1016, 1000, 976, 448, 192, 576, 0, 0, 0, 0], [1016, 968, 1008, 448, 192, 576, 0, 0, 0, 0], [144, 992, 992, 976, 0, 896, 384, 0, 0, 0], [144, 992, 1008, 976, 0, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_064.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_065.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_066.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_067.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0012_excludes (r := [1016, 1000, 976, 448, 192, 576, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_069.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_070.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_071.first_cover order) after

theorem typed_original_dispositions_14_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock14.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock14.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock14.extract 72 80).toList = [[144, 992, 1008, 960, 0, 896, 384, 0, 0, 0], [144, 992, 944, 976, 0, 896, 384, 0, 0, 0], [144, 992, 944, 960, 0, 896, 384, 0, 0, 0], [144, 1008, 1008, 976, 0, 896, 384, 0, 0, 0], [144, 1008, 1008, 960, 0, 896, 384, 0, 0, 0], [984, 1000, 1008, 448, 192, 576, 0, 0, 0, 0], [144, 1008, 944, 976, 0, 896, 384, 0, 0, 0], [144, 1008, 944, 960, 0, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_072.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_073.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo008_excludes (r := [144, 992, 944, 960, 0, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_075.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_076.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_077.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_078.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_079.excludes order after

theorem typed_original_dispositions_14_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock14.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock14.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock14.extract 80 88).toList = [[192, 1008, 976, 992, 448, 576, 0, 0, 0, 0], [192, 1008, 976, 864, 448, 576, 0, 0, 0, 0], [400, 992, 992, 944, 0, 384, 640, 0, 0, 0], [400, 992, 1008, 944, 0, 384, 640, 0, 0, 0], [400, 992, 1008, 928, 0, 384, 640, 0, 0, 0], [400, 992, 944, 976, 0, 384, 640, 0, 0, 0], [400, 992, 944, 960, 0, 384, 640, 0, 0, 0], [400, 992, 944, 720, 0, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_080.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_081.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_082.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_083.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_084.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_085.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_086.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_087.first_cover order) after

theorem typed_original_dispositions_14_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock14.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock14.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock14.extract 88 96).toList = [[400, 992, 928, 976, 0, 384, 640, 0, 0, 0], [400, 992, 928, 720, 0, 384, 640, 0, 0, 0], [400, 1008, 1008, 944, 0, 384, 640, 0, 0, 0], [400, 1008, 1008, 928, 0, 384, 640, 0, 0, 0], [400, 1008, 944, 976, 0, 384, 640, 0, 0, 0], [400, 1008, 944, 960, 0, 384, 640, 0, 0, 0], [400, 1008, 944, 720, 0, 384, 640, 0, 0, 0], [400, 1008, 928, 976, 0, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_088.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_089.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_090.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_091.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_092.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_093.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_094.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_095.first_cover order) after

#print axioms typed_original_dispositions_14_064
#print axioms typed_original_dispositions_14_072
#print axioms typed_original_dispositions_14_080
#print axioms typed_original_dispositions_14_088
end FiniteTopology.R865TenTargetReplay
