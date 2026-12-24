module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors1204
public import FiniteTopologyR865OriginalTenGeometricDonors1692
public import FiniteTopologyR865OriginalTenGeometricDonors1596
public import FiniteTopologyR865OriginalTenGeometricDonors1288
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0376
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0288
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0032
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1600
public import FiniteTopologyR865OriginalTenGeometricDonors1292
public import FiniteTopologyR865TenOriginalFirstTwoWindow0041
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1480
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1192
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0772
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1352
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1036
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0484
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0688
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0880
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0860
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0204
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0324
public import FiniteTopologyR865TenOriginalFirstTwoWindow0110
public import FiniteTopologyR865OriginalTenGeometricDonors1724
public import FiniteTopologyR865OriginalTenGeometricDonors1712
public import FiniteTopologyR865OriginalTenGeometricDonors1660
public import FiniteTopologyR865OriginalTenGeometricDonors1644
public import FiniteTopologyR865OriginalTenGeometricDonors1652
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors032_031
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1552

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_34_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock34.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock34.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock34.extract 32 40).toList = [[848, 976, 1008, 1008, 0, 960, 0, 768, 0, 0], [840, 1008, 1016, 0, 960, 960, 0, 768, 0, 0], [840, 1016, 1016, 0, 960, 960, 0, 768, 0, 0], [848, 960, 1008, 1008, 0, 960, 0, 768, 0, 0], [864, 928, 960, 928, 928, 0, 0, 768, 0, 0], [864, 928, 960, 928, 960, 0, 0, 768, 0, 0], [864, 1016, 1016, 928, 960, 0, 0, 768, 0, 0], [1020, 1020, 864, 928, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_032.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_033.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_034.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_035.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_036.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_037.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_038.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_039.excludes order after

theorem typed_original_dispositions_34_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock34.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock34.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock34.extract 40 48).toList = [[960, 1016, 1016, 864, 928, 0, 0, 768, 0, 0], [848, 912, 1008, 1008, 0, 960, 0, 768, 0, 0], [1020, 1020, 896, 896, 384, 384, 384, 0, 0, 0], [384, 1016, 1016, 896, 896, 384, 384, 0, 0, 0], [384, 384, 1008, 1008, 896, 896, 384, 0, 0, 0], [384, 384, 384, 992, 992, 896, 896, 0, 0, 0], [896, 1016, 1016, 896, 384, 384, 384, 0, 0, 0], [896, 384, 1008, 1008, 896, 384, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_040.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_041.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0041_excludes (r := [1020, 1020, 896, 896, 384, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_043.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_044.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_045.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_046.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_047.excludes order after

theorem typed_original_dispositions_34_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock34.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock34.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock34.extract 48 56).toList = [[896, 384, 384, 992, 992, 896, 384, 0, 0, 0], [784, 784, 992, 992, 0, 768, 768, 768, 0, 0], [784, 784, 992, 1008, 0, 768, 768, 768, 0, 0], [784, 784, 1008, 1008, 0, 768, 768, 768, 0, 0], [800, 800, 768, 960, 960, 0, 768, 768, 0, 0], [800, 800, 768, 960, 992, 0, 768, 768, 0, 0], [800, 800, 768, 992, 992, 0, 768, 768, 0, 0], [832, 832, 768, 768, 960, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_048.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_049.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_050.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_051.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_052.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_053.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_054.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0110_excludes (r := [832, 832, 768, 768, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_34_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock34.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock34.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock34.extract 56 64).toList = [[1016, 1016, 1016, 896, 896, 384, 384, 0, 0, 0], [1016, 1016, 952, 896, 896, 384, 384, 0, 0, 0], [1016, 1016, 920, 896, 896, 384, 384, 0, 0, 0], [1016, 1016, 1000, 896, 896, 384, 384, 0, 0, 0], [1016, 1016, 936, 896, 896, 384, 384, 0, 0, 0], [1016, 1016, 480, 896, 896, 384, 384, 0, 0, 0], [1016, 1016, 992, 896, 896, 384, 384, 0, 0, 0], [1016, 1016, 928, 896, 896, 384, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_056.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_057.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_058.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_059.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_060.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_061.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst034_062.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_063.excludes order after

#print axioms typed_original_dispositions_34_032
#print axioms typed_original_dispositions_34_040
#print axioms typed_original_dispositions_34_048
#print axioms typed_original_dispositions_34_056
end FiniteTopology.R865TenTargetReplay
