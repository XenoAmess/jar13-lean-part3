module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenImmediateOrdTwo021
public import FiniteTopologyR865OriginalTenGeometricDonors0728
public import FiniteTopologyR865TenOriginalFirstTwoWindow0002
public import FiniteTopologyR865OriginalTenGeometricDonors0476
public import FiniteTopologyR865OriginalTenGeometricDonors0588
public import FiniteTopologyR865OriginalTenGeometricDonors0212
public import FiniteTopologyR865OriginalTenGeometricDonors0092
public import FiniteTopologyR865TenOriginalFirstTwoWindow0056
public import FiniteTopologyR865TenOriginalFirstTwoWindow0057
public import FiniteTopologyR865OriginalTenGeometricDonors1072
public import FiniteTopologyR865OriginalTenGeometricDonors1576
public import FiniteTopologyR865OriginalTenGeometricDonors0556
public import FiniteTopologyR865OriginalTenGeometricDonors1336
public import FiniteTopologyR865OriginalTenGeometricDonors0308
public import FiniteTopologyR865TenOriginalFirstTwoWindow0089
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1512
public import FiniteTopologyR865OriginalTenGeometricDonors1484
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1304
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1424
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1212
public import FiniteTopologyR865OriginalTenGeometricDonors1200
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0960
public import FiniteTopologyR865TenOriginalFirstTwoWindow0020
public import FiniteTopologyR865OriginalTenGeometricDonors1160
public import FiniteTopologyR865OriginalTenGeometricDonors0900
public import FiniteTopologyR865TenOriginalFirstTwoWindow0004

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_33_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock33.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock33.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock33.extract 0 8).toList = [[1020, 1020, 960, 192, 320, 576, 0, 0, 0, 0], [576, 1016, 1016, 960, 192, 320, 0, 0, 0, 0], [320, 576, 1008, 1008, 960, 192, 0, 0, 0, 0], [960, 1016, 1016, 192, 320, 576, 0, 0, 0, 0], [912, 144, 992, 992, 0, 384, 640, 0, 0, 0], [912, 144, 992, 1008, 0, 384, 640, 0, 0, 0], [912, 144, 1008, 1008, 0, 384, 640, 0, 0, 0], [864, 288, 320, 992, 992, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo021_excludes (r := [1020, 1020, 960, 192, 320, 576, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo021_excludes (r := [576, 1016, 1016, 960, 192, 320, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo021_excludes (r := [320, 576, 1008, 1008, 960, 192, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_003.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0002_excludes (r := [912, 144, 992, 992, 0, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_005.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_006.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_007.first_cover order) after

theorem typed_original_dispositions_33_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock33.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock33.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock33.extract 8 16).toList = [[864, 288, 320, 992, 928, 0, 0, 768, 0, 0], [864, 288, 320, 928, 928, 0, 0, 768, 0, 0], [864, 288, 320, 928, 960, 0, 0, 768, 0, 0], [904, 1008, 1016, 0, 384, 640, 768, 0, 0, 0], [904, 1016, 1016, 0, 384, 640, 768, 0, 0, 0], [912, 768, 992, 1008, 0, 384, 640, 0, 0, 0], [912, 768, 1008, 1008, 0, 384, 640, 0, 0, 0], [864, 288, 544, 992, 992, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_008.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0056_excludes (r := [864, 288, 320, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0057_excludes (r := [864, 288, 320, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_011.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_012.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_013.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_014.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_015.first_cover order) after

theorem typed_original_dispositions_33_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock33.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock33.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock33.extract 16 24).toList = [[864, 288, 544, 992, 928, 0, 0, 768, 0, 0], [864, 288, 544, 992, 960, 0, 0, 768, 0, 0], [864, 288, 544, 928, 960, 0, 0, 768, 0, 0], [864, 288, 544, 960, 960, 0, 0, 768, 0, 0], [1016, 1016, 1008, 960, 192, 320, 0, 0, 0, 0], [1016, 1016, 976, 960, 192, 320, 0, 0, 0, 0], [1016, 1016, 720, 960, 192, 320, 0, 0, 0, 0], [1016, 984, 1008, 960, 192, 320, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_016.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_017.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0057_excludes (r := [864, 288, 544, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0089_excludes (r := [864, 288, 544, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original033_020.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_021.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original033_022.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original033_023.excludes order after

theorem typed_original_dispositions_33_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock33.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock33.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock33.extract 24 32).toList = [[1016, 984, 992, 960, 192, 320, 0, 0, 0, 0], [1016, 984, 864, 960, 192, 320, 0, 0, 0, 0], [320, 1008, 1008, 992, 960, 192, 0, 0, 0, 0], [320, 1008, 1008, 736, 960, 192, 0, 0, 0, 0], [984, 1000, 1008, 960, 192, 320, 0, 0, 0, 0], [912, 992, 992, 1008, 0, 384, 640, 0, 0, 0], [912, 992, 992, 944, 0, 384, 640, 0, 0, 0], [912, 992, 992, 432, 0, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original033_024.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo021_excludes (r := [1016, 984, 864, 960, 192, 320, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_026.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original033_027.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0020_excludes (r := [984, 1000, 1008, 960, 192, 320, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_029.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_030.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0004_excludes (r := [912, 992, 992, 432, 0, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_33_000
#print axioms typed_original_dispositions_33_008
#print axioms typed_original_dispositions_33_016
#print axioms typed_original_dispositions_33_024
end FiniteTopology.R865TenTargetReplay
