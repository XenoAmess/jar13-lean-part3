module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors0964
public import FiniteTopologyR865OriginalTenGeometricDonors0968
public import FiniteTopologyR865TenOriginalFirstTwoWindow0110
public import FiniteTopologyR865OriginalTenGeometricDonors0188
public import FiniteTopologyR865OriginalTenGeometricDonors1592
public import FiniteTopologyR865OriginalTenGeometricDonors1580
public import FiniteTopologyR865OriginalTenGeometricDonors1484
public import FiniteTopologyR865OriginalTenGeometricDonors1196
public import FiniteTopologyR865OriginalTenGeometricDonors1632
public import FiniteTopologyR865OriginalTenGeometricDonors1284
public import FiniteTopologyR865OriginalTenGeometricDonors0892
public import FiniteTopologyR865OriginalTenGeometricDonors0720
public import FiniteTopologyR865OriginalTenGeometricDonors0388
public import FiniteTopologyR865TenSplitMixed028_110Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors0824
public import FiniteTopologyR865OriginalTenGeometricDonors1144
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0164
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0660
public import FiniteTopologyR865OriginalTenGeometricDonors1676
public import FiniteTopologyR865OriginalTenGeometricDonors1596
public import FiniteTopologyR865TenOriginalFirstTwoWindow0042
public import FiniteTopologyR865TenOriginalFirstTwoWindow0106
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1508
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1536
public import FiniteTopologyR865OriginalTenGeometricDonors1408
public import FiniteTopologyR865OriginalTenImmediateOrdTwo019
public import FiniteTopologyR865OriginalTenGeometricDonors0924
public import FiniteTopologyR865OriginalTenGeometricDonors0644

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_28_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock28.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock28.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock28.extract 96 104).toList = [[864, 800, 352, 992, 928, 0, 0, 768, 0, 0], [864, 800, 352, 992, 960, 0, 0, 768, 0, 0], [864, 800, 352, 928, 928, 0, 0, 768, 0, 0], [864, 800, 352, 928, 960, 0, 0, 768, 0, 0], [864, 800, 352, 960, 960, 0, 0, 768, 0, 0], [1020, 1020, 960, 448, 704, 768, 0, 0, 0, 0], [768, 1016, 1016, 960, 448, 704, 0, 0, 0, 0], [704, 1016, 1016, 960, 448, 768, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_096.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_097.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0110_excludes (r := [864, 800, 352, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_099.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_100.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_101.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_102.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_103.first_cover order) after

theorem typed_original_dispositions_28_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock28.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock28.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock28.extract 104 112).toList = [[704, 768, 1008, 1008, 960, 448, 0, 0, 0, 0], [448, 704, 1008, 1008, 960, 768, 0, 0, 0, 0], [960, 1016, 1016, 448, 704, 768, 0, 0, 0, 0], [960, 768, 1008, 1008, 448, 704, 0, 0, 0, 0], [960, 704, 1008, 1008, 448, 768, 0, 0, 0, 0], [928, 416, 544, 992, 992, 0, 896, 0, 0, 0], [864, 352, 608, 992, 992, 0, 0, 768, 0, 0], [864, 352, 608, 992, 928, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_104.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_105.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_106.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_107.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_108.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_109.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed028_110.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_111.first_cover order) after

theorem typed_original_dispositions_28_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock28.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock28.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock28.extract 112 120).toList = [[864, 352, 608, 928, 928, 0, 0, 768, 0, 0], [864, 352, 608, 928, 960, 0, 0, 768, 0, 0], [1016, 1016, 1016, 960, 448, 704, 0, 0, 0, 0], [1016, 1016, 984, 960, 448, 704, 0, 0, 0, 0], [1016, 1016, 1008, 960, 448, 704, 0, 0, 0, 0], [1016, 1016, 976, 960, 448, 704, 0, 0, 0, 0], [1016, 984, 1000, 960, 448, 704, 0, 0, 0, 0], [1016, 984, 1008, 960, 448, 704, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_112.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_113.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_114.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_115.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_116.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_117.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0042_excludes (r := [1016, 984, 1000, 960, 448, 704, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0106_excludes (r := [1016, 984, 1008, 960, 448, 704, 0, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_28_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock28.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock28.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock28.extract 120 128).toList = [[1016, 984, 992, 960, 448, 704, 0, 0, 0, 0], [704, 1008, 1008, 1008, 960, 448, 0, 0, 0, 0], [704, 1008, 1008, 992, 960, 448, 0, 0, 0, 0], [984, 1000, 1008, 960, 448, 704, 0, 0, 0, 0], [960, 1008, 1008, 1008, 448, 704, 0, 0, 0, 0], [960, 1008, 1008, 976, 448, 704, 0, 0, 0, 0], [960, 1008, 976, 992, 448, 704, 0, 0, 0, 0], [928, 416, 992, 992, 992, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_120.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_121.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_122.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo019_excludes (r := [984, 1000, 1008, 960, 448, 704, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_124.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_125.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_126.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_127.first_cover order) after

#print axioms typed_original_dispositions_28_096
#print axioms typed_original_dispositions_28_104
#print axioms typed_original_dispositions_28_112
#print axioms typed_original_dispositions_28_120
end FiniteTopology.R865TenTargetReplay
