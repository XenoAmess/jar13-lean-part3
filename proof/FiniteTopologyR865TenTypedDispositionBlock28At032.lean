module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors034_007
public import FiniteTopologyR865OriginalTenGeometricDonors1604
public import FiniteTopologyR865OriginalTenGeometricDonors1624
public import FiniteTopologyR865OriginalTenGeometricDonors1444
public import FiniteTopologyR865OriginalTenGeometricDonors1524
public import FiniteTopologyR865OriginalTenGeometricDonors1480
public import FiniteTopologyR865OriginalTenGeometricDonors1280
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors023_044
public import FiniteTopologyR865OriginalTenGeometricDonors1680
public import FiniteTopologyR865OriginalTenGeometricDonors0832
public import FiniteTopologyR865TenSplitMixed028_043Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors1144
public import FiniteTopologyR865OriginalTenGeometricDonors1500
public import FiniteTopologyR865TenOriginalFirstTwoWindow0065
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1468
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1472
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1064
public import FiniteTopologyR865OriginalTenGeometricDonors1716
public import FiniteTopologyR865OriginalTenGeometricDonors1024
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0724
public import FiniteTopologyR865OriginalTenGeometricDonors1612
public import FiniteTopologyR865TenSplitMixed028_056Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors1224
public import FiniteTopologyR865TenOriginalFirstTwoWindow0040
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1456
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1344
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0956
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0912

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_28_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock28.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock28.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock28.extract 32 40).toList = [[1016, 1016, 1008, 960, 448, 448, 0, 0, 0, 0], [1016, 1016, 976, 960, 448, 448, 0, 0, 0, 0], [1016, 984, 1008, 960, 448, 448, 0, 0, 0, 0], [1016, 984, 992, 960, 448, 448, 0, 0, 0, 0], [448, 1008, 1008, 992, 960, 448, 0, 0, 0, 0], [984, 1000, 1008, 960, 448, 448, 0, 0, 0, 0], [912, 992, 992, 1008, 0, 896, 896, 0, 0, 0], [912, 992, 992, 944, 0, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst028_032.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_033.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_034.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_035.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_036.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_037.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_038.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_039.first_cover order) after

theorem typed_original_dispositions_28_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock28.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock28.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock28.extract 40 48).toList = [[912, 992, 1008, 1008, 0, 896, 896, 0, 0, 0], [912, 992, 1008, 944, 0, 896, 896, 0, 0, 0], [912, 992, 944, 976, 0, 896, 896, 0, 0, 0], [912, 1008, 1008, 1008, 0, 896, 896, 0, 0, 0], [912, 1008, 1008, 944, 0, 896, 896, 0, 0, 0], [912, 1008, 944, 976, 0, 896, 896, 0, 0, 0], [928, 896, 992, 992, 992, 0, 896, 0, 0, 0], [1020, 1020, 960, 448, 704, 448, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst028_040.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_041.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_042.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed028_043.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_044.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_045.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_046.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0065_excludes (r := [1020, 1020, 960, 448, 704, 448, 0, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_28_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock28.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock28.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock28.extract 48 56).toList = [[448, 1016, 1016, 960, 448, 704, 0, 0, 0, 0], [704, 1016, 1016, 960, 448, 448, 0, 0, 0, 0], [704, 448, 1008, 1008, 960, 448, 0, 0, 0, 0], [448, 448, 1008, 1008, 960, 704, 0, 0, 0, 0], [960, 1016, 1016, 448, 704, 448, 0, 0, 0, 0], [960, 448, 1008, 1008, 448, 704, 0, 0, 0, 0], [912, 400, 992, 992, 0, 896, 896, 0, 0, 0], [912, 400, 992, 1008, 0, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_048.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_049.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_050.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_051.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_052.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_053.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_054.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_055.first_cover order) after

theorem typed_original_dispositions_28_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock28.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock28.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock28.extract 56 64).toList = [[912, 400, 1008, 1008, 0, 896, 896, 0, 0, 0], [928, 416, 896, 992, 992, 0, 896, 0, 0, 0], [928, 416, 416, 992, 992, 0, 896, 0, 0, 0], [1020, 1020, 960, 448, 704, 192, 0, 0, 0, 0], [192, 1016, 1016, 960, 448, 704, 0, 0, 0, 0], [704, 1016, 1016, 960, 448, 192, 0, 0, 0, 0], [704, 192, 1008, 1008, 960, 448, 0, 0, 0, 0], [448, 704, 1008, 1008, 960, 192, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed028_056.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_057.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_058.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0040_excludes (r := [1020, 1020, 960, 448, 704, 192, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_060.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_061.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_062.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_063.excludes order after

#print axioms typed_original_dispositions_28_032
#print axioms typed_original_dispositions_28_040
#print axioms typed_original_dispositions_28_048
#print axioms typed_original_dispositions_28_056
end FiniteTopology.R865TenTargetReplay
