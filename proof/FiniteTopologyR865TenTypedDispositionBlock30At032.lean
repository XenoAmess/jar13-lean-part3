module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstTwoWindow0069
public import FiniteTopologyR865TenOriginalFirstTwoWindow0098
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1584
public import FiniteTopologyR865TenOriginalFirstTwoWindow0038
public import FiniteTopologyR865OriginalTenGeometricDonors1568
public import FiniteTopologyR865OriginalTenGeometricDonors1548
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1496
public import FiniteTopologyR865TenOriginalFirstTwoWindow0036
public import FiniteTopologyR865TenOriginalFirstTwoWindow0031
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1416
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1348
public import FiniteTopologyR865OriginalTenImmediateOrdTwo019
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1524
public import FiniteTopologyR865OriginalTenGeometricDonors1376
public import FiniteTopologyR865OriginalTenImmediateCollapse000
public import FiniteTopologyR865OriginalTenGeometricDonors1288
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1064
public import FiniteTopologyR865OriginalTenGeometricDonors1200
public import FiniteTopologyR865OriginalTenGeometricDonors1160
public import FiniteTopologyR865OriginalTenGeometricDonors0896
public import FiniteTopologyR865OriginalTenGeometricDonors1500
public import FiniteTopologyR865OriginalTenGeometricDonors0724
public import FiniteTopologyR865OriginalTenGeometricDonors0584
public import FiniteTopologyR865TenSplitMixed030_058Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors1228
public import FiniteTopologyR865OriginalTenGeometricDonors0392
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0156
public import FiniteTopologyR865OriginalTenGeometricDonors0300

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_30_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock30.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock30.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock30.extract 32 40).toList = [[1016, 1016, 1016, 960, 448, 576, 0, 0, 0, 0], [1016, 1016, 984, 960, 448, 576, 0, 0, 0, 0], [1016, 1016, 1000, 960, 448, 576, 0, 0, 0, 0], [1016, 1016, 1008, 960, 448, 576, 0, 0, 0, 0], [1016, 1016, 976, 960, 448, 576, 0, 0, 0, 0], [1016, 1016, 992, 960, 448, 576, 0, 0, 0, 0], [1016, 1016, 736, 960, 448, 576, 0, 0, 0, 0], [1016, 984, 1000, 960, 448, 576, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0069_excludes (r := [1016, 1016, 1016, 960, 448, 576, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0098_excludes (r := [1016, 1016, 984, 960, 448, 576, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_034.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0038_excludes (r := [1016, 1016, 1008, 960, 448, 576, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_036.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_037.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_038.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0036_excludes (r := [1016, 984, 1000, 960, 448, 576, 0, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_30_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock30.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock30.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock30.extract 40 48).toList = [[1016, 984, 1008, 960, 448, 576, 0, 0, 0, 0], [1016, 984, 992, 960, 448, 576, 0, 0, 0, 0], [1016, 984, 736, 960, 448, 576, 0, 0, 0, 0], [1016, 1000, 1008, 960, 448, 576, 0, 0, 0, 0], [1016, 1000, 976, 960, 448, 576, 0, 0, 0, 0], [576, 1008, 1008, 1008, 960, 448, 0, 0, 0, 0], [576, 1008, 1008, 992, 960, 448, 0, 0, 0, 0], [984, 1000, 1008, 960, 448, 576, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0031_excludes (r := [1016, 984, 1008, 960, 448, 576, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_041.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_042.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo019_excludes (r := [1016, 1000, 1008, 960, 448, 576, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo019_excludes (r := [1016, 1000, 976, 960, 448, 576, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_045.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_046.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldCollapse000_excludes (r := [984, 1000, 1008, 960, 448, 576, 0, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_30_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock30.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock30.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock30.extract 48 56).toList = [[448, 1008, 1008, 1008, 960, 576, 0, 0, 0, 0], [448, 1008, 1008, 992, 960, 576, 0, 0, 0, 0], [448, 1008, 1008, 736, 960, 576, 0, 0, 0, 0], [960, 1008, 1008, 1008, 448, 576, 0, 0, 0, 0], [960, 1008, 1008, 976, 448, 576, 0, 0, 0, 0], [960, 1008, 1008, 992, 448, 576, 0, 0, 0, 0], [960, 1008, 1008, 736, 448, 576, 0, 0, 0, 0], [960, 1008, 976, 992, 448, 576, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_048.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_049.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_050.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_051.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_052.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_053.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_054.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_055.first_cover order) after

theorem typed_original_dispositions_30_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock30.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock30.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock30.extract 56 64).toList = [[960, 1008, 976, 736, 448, 576, 0, 0, 0, 0], [928, 160, 992, 992, 992, 0, 896, 0, 0, 0], [864, 352, 992, 992, 992, 0, 0, 768, 0, 0], [864, 352, 992, 992, 928, 0, 0, 768, 0, 0], [864, 352, 992, 928, 928, 0, 0, 768, 0, 0], [864, 352, 992, 928, 960, 0, 0, 768, 0, 0], [864, 352, 928, 928, 928, 0, 0, 768, 0, 0], [864, 352, 928, 960, 928, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_056.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_057.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed030_058.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_059.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_060.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_061.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original030_062.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric030_063.first_cover order) after

#print axioms typed_original_dispositions_30_032
#print axioms typed_original_dispositions_30_040
#print axioms typed_original_dispositions_30_048
#print axioms typed_original_dispositions_30_056
end FiniteTopology.R865TenTargetReplay
