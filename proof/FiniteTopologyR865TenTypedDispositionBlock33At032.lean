module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors1152
public import FiniteTopologyR865OriginalTenGeometricDonors0728
public import FiniteTopologyR865OriginalTenGeometricDonors0732
public import FiniteTopologyR865OriginalTenGeometricDonors0900
public import FiniteTopologyR865OriginalTenGeometricDonors1412
public import FiniteTopologyR865OriginalTenGeometricDonors0556
public import FiniteTopologyR865OriginalTenGeometricDonors0560
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0224
public import FiniteTopologyR865OriginalTenGeometricDonors0656
public import FiniteTopologyR865OriginalTenGeometricDonors0808
public import FiniteTopologyR865OriginalTenGeometricDonors0744
public import FiniteTopologyR865OriginalTenGeometricDonors1340
public import FiniteTopologyR865OriginalTenGeometricDonors0476
public import FiniteTopologyR865OriginalTenGeometricDonors0400
public import FiniteTopologyR865OriginalTenGeometricDonors0588
public import FiniteTopologyR865OriginalTenGeometricDonors0416
public import FiniteTopologyR865OriginalTenGeometricDonors1232
public import FiniteTopologyR865OriginalTenGeometricDonors0404
public import FiniteTopologyR865OriginalTenGeometricDonors0336
public import FiniteTopologyR865OriginalTenGeometricDonors0308
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0008
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0172
public import FiniteTopologyR865OriginalTenImmediateOrdTwo021

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_33_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock33.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock33.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock33.extract 32 40).toList = [[912, 992, 1008, 1008, 0, 384, 640, 0, 0, 0], [912, 992, 1008, 944, 0, 384, 640, 0, 0, 0], [912, 992, 1008, 928, 0, 384, 640, 0, 0, 0], [912, 992, 1008, 432, 0, 384, 640, 0, 0, 0], [912, 992, 944, 976, 0, 384, 640, 0, 0, 0], [912, 992, 944, 960, 0, 384, 640, 0, 0, 0], [912, 992, 944, 720, 0, 384, 640, 0, 0, 0], [912, 992, 928, 720, 0, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_032.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_033.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_034.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_035.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_036.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_037.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_038.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original033_039.excludes order after

theorem typed_original_dispositions_33_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock33.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock33.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock33.extract 40 48).toList = [[912, 992, 432, 720, 0, 384, 640, 0, 0, 0], [912, 1008, 1008, 1008, 0, 384, 640, 0, 0, 0], [912, 1008, 1008, 944, 0, 384, 640, 0, 0, 0], [912, 1008, 1008, 928, 0, 384, 640, 0, 0, 0], [912, 1008, 1008, 432, 0, 384, 640, 0, 0, 0], [912, 1008, 944, 976, 0, 384, 640, 0, 0, 0], [912, 1008, 944, 960, 0, 384, 640, 0, 0, 0], [912, 1008, 944, 720, 0, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_040.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_041.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_042.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_043.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_044.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_045.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_046.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_047.first_cover order) after

theorem typed_original_dispositions_33_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock33.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock33.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock33.extract 48 56).toList = [[912, 1008, 928, 960, 0, 384, 640, 0, 0, 0], [912, 1008, 928, 720, 0, 384, 640, 0, 0, 0], [912, 1008, 432, 720, 0, 384, 640, 0, 0, 0], [864, 288, 992, 992, 992, 0, 0, 768, 0, 0], [864, 288, 992, 992, 928, 0, 0, 768, 0, 0], [864, 288, 992, 992, 960, 0, 0, 768, 0, 0], [864, 288, 992, 928, 928, 0, 0, 768, 0, 0], [864, 288, 992, 928, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_048.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_049.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_050.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_051.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_052.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_053.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_054.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_055.first_cover order) after

theorem typed_original_dispositions_33_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock33.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock33.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock33.extract 56 64).toList = [[864, 288, 992, 960, 960, 0, 0, 768, 0, 0], [864, 288, 928, 928, 960, 0, 0, 768, 0, 0], [864, 288, 928, 960, 960, 0, 0, 768, 0, 0], [864, 288, 960, 960, 960, 0, 0, 768, 0, 0], [1020, 1020, 960, 192, 768, 192, 0, 0, 0, 0], [192, 1016, 1016, 960, 192, 768, 0, 0, 0, 0], [768, 1016, 1016, 960, 192, 192, 0, 0, 0, 0], [768, 192, 1008, 1008, 960, 192, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_056.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original033_057.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original033_058.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original033_059.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo021_excludes (r := [1020, 1020, 960, 192, 768, 192, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo021_excludes (r := [192, 1016, 1016, 960, 192, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo021_excludes (r := [768, 1016, 1016, 960, 192, 192, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo021_excludes (r := [768, 192, 1008, 1008, 960, 192, 0, 0, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_33_032
#print axioms typed_original_dispositions_33_040
#print axioms typed_original_dispositions_33_048
#print axioms typed_original_dispositions_33_056
end FiniteTopology.R865TenTargetReplay
