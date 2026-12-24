module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1492
public import FiniteTopologyR865OriginalTenGeometricDonors1564
public import FiniteTopologyR865OriginalTenGeometricDonors1448
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1388
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1508
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1412
public import FiniteTopologyR865OriginalTenGeometricDonors1368
public import FiniteTopologyR865TenOriginalFirstTwoWindow0026
public import FiniteTopologyR865OriginalTenGeometricDonors1200
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1064
public import FiniteTopologyR865OriginalTenGeometricDonors1248
public import FiniteTopologyR865OriginalTenGeometricDonors1144
public import FiniteTopologyR865OriginalTenGeometricDonors0896
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0728
public import FiniteTopologyR865OriginalTenGeometricDonors1284
public import FiniteTopologyR865OriginalTenGeometricDonors1148
public import FiniteTopologyR865OriginalTenGeometricDonors1612
public import FiniteTopologyR865OriginalTenGeometricDonors1024
public import FiniteTopologyR865OriginalTenGeometricDonors0552
public import FiniteTopologyR865OriginalTenGeometricDonors0720
public import FiniteTopologyR865OriginalTenGeometricDonors0800
public import FiniteTopologyR865OriginalTenGeometricDonors1680
public import FiniteTopologyR865OriginalTenGeometricDonors1656
public import FiniteTopologyR865OriginalTenGeometricDonors1576
public import FiniteTopologyR865OriginalTenGeometricDonors0644
public import FiniteTopologyR865OriginalTenGeometricDonors0584
public import FiniteTopologyR865OriginalTenGeometricDonors0724
public import FiniteTopologyR865TenSplitMixed029_063Terminal

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_29_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock29.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock29.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock29.extract 32 40).toList = [[1016, 1016, 736, 960, 448, 192, 0, 0, 0, 0], [1016, 984, 1008, 960, 448, 192, 0, 0, 0, 0], [1016, 984, 992, 960, 448, 192, 0, 0, 0, 0], [1016, 984, 736, 960, 448, 192, 0, 0, 0, 0], [1016, 1000, 1008, 960, 448, 192, 0, 0, 0, 0], [1016, 1000, 976, 960, 448, 192, 0, 0, 0, 0], [192, 1008, 1008, 992, 960, 448, 0, 0, 0, 0], [984, 1000, 1008, 960, 448, 192, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_032.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_033.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_034.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_035.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_036.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_037.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_038.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0026_excludes (r := [984, 1000, 1008, 960, 448, 192, 0, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_29_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock29.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock29.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock29.extract 40 48).toList = [[448, 1008, 1008, 992, 960, 192, 0, 0, 0, 0], [448, 1008, 1008, 736, 960, 192, 0, 0, 0, 0], [912, 992, 992, 1008, 0, 896, 384, 0, 0, 0], [912, 992, 992, 944, 0, 896, 384, 0, 0, 0], [912, 992, 992, 976, 0, 896, 384, 0, 0, 0], [912, 992, 992, 464, 0, 896, 384, 0, 0, 0], [912, 992, 1008, 1008, 0, 896, 384, 0, 0, 0], [912, 992, 1008, 944, 0, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_040.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_041.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_042.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_043.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_044.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_045.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_046.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_047.first_cover order) after

theorem typed_original_dispositions_29_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock29.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock29.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock29.extract 48 56).toList = [[912, 992, 1008, 976, 0, 896, 384, 0, 0, 0], [912, 992, 1008, 960, 0, 896, 384, 0, 0, 0], [912, 992, 1008, 464, 0, 896, 384, 0, 0, 0], [912, 992, 944, 976, 0, 896, 384, 0, 0, 0], [912, 992, 944, 960, 0, 896, 384, 0, 0, 0], [912, 992, 944, 464, 0, 896, 384, 0, 0, 0], [912, 1008, 1008, 1008, 0, 896, 384, 0, 0, 0], [912, 1008, 1008, 944, 0, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_048.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_049.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_050.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_051.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_052.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_053.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_054.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_055.first_cover order) after

theorem typed_original_dispositions_29_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock29.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock29.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock29.extract 56 64).toList = [[912, 1008, 1008, 976, 0, 896, 384, 0, 0, 0], [912, 1008, 1008, 960, 0, 896, 384, 0, 0, 0], [912, 1008, 1008, 464, 0, 896, 384, 0, 0, 0], [912, 1008, 944, 976, 0, 896, 384, 0, 0, 0], [912, 1008, 944, 960, 0, 896, 384, 0, 0, 0], [912, 1008, 944, 464, 0, 896, 384, 0, 0, 0], [928, 384, 992, 992, 992, 0, 896, 0, 0, 0], [864, 800, 992, 992, 992, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_056.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_057.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_058.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_059.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_060.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_061.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_062.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed029_063.verified_original_disposition

#print axioms typed_original_dispositions_29_032
#print axioms typed_original_dispositions_29_040
#print axioms typed_original_dispositions_29_048
#print axioms typed_original_dispositions_29_056
end FiniteTopology.R865TenTargetReplay
