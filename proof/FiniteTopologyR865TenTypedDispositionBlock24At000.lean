module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstTwoWindow0104
public import FiniteTopologyR865OriginalTenGeometricDonors0708
public import FiniteTopologyR865TenOriginalFirstTwoWindow0035
public import FiniteTopologyR865OriginalTenGeometricDonors0884
public import FiniteTopologyR865OriginalTenGeometricDonors0788
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors017_086
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors019_098
public import FiniteTopologyR865OriginalTenGeometricDonors0924
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors025_026
public import FiniteTopologyR865OriginalTenGeometricDonors1020
public import FiniteTopologyR865OriginalTenGeometricDonors0632
public import FiniteTopologyR865OriginalTenGeometricDonors0676
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0428
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0480
public import FiniteTopologyR865TenOriginalFirstTwoWindow0004
public import FiniteTopologyR865TenSplitMixed024_019Terminal
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors024_020
public import FiniteTopologyR865OriginalTenGeometricDonors0332
public import FiniteTopologyR865OriginalTenGeometricDonors0376
public import FiniteTopologyR865OriginalTenGeometricDonors0460
public import FiniteTopologyR865OriginalTenGeometricDonors0240
public import FiniteTopologyR865OriginalTenGeometricDonors0380
public import FiniteTopologyR865OriginalTenGeometricDonors0416
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0024

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_24_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock24.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock24.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock24.extract 0 8).toList = [[784, 48, 976, 992, 0, 0, 0, 768, 0, 0], [784, 48, 992, 992, 0, 0, 0, 768, 0, 0], [784, 48, 992, 960, 0, 0, 0, 768, 0, 0], [992, 1016, 984, 0, 0, 896, 384, 0, 0, 0], [992, 952, 984, 0, 0, 896, 384, 0, 0, 0], [1016, 1016, 984, 0, 0, 896, 384, 0, 0, 0], [1016, 1016, 968, 0, 0, 896, 384, 0, 0, 0], [1016, 1016, 960, 0, 0, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0104_excludes (r := [784, 48, 976, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_001.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0035_excludes (r := [784, 48, 992, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_003.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_004.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst024_005.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst024_006.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_007.first_cover order) after

theorem typed_original_dispositions_24_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock24.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock24.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock24.extract 8 16).toList = [[1016, 1000, 984, 0, 0, 896, 384, 0, 0, 0], [1016, 1000, 976, 0, 0, 896, 384, 0, 0, 0], [1016, 952, 984, 0, 0, 896, 384, 0, 0, 0], [1016, 952, 968, 0, 0, 896, 384, 0, 0, 0], [1016, 952, 960, 0, 0, 896, 384, 0, 0, 0], [1016, 936, 984, 0, 0, 896, 384, 0, 0, 0], [1016, 936, 976, 0, 0, 896, 384, 0, 0, 0], [1000, 1008, 984, 0, 0, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst024_008.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_009.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_010.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_011.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_012.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_013.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original024_014.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_015.first_cover order) after

theorem typed_original_dispositions_24_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock24.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock24.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock24.extract 16 24).toList = [[1000, 952, 984, 0, 0, 896, 384, 0, 0, 0], [1000, 952, 976, 0, 0, 896, 384, 0, 0, 0], [1000, 944, 984, 0, 0, 896, 384, 0, 0, 0], [784, 1008, 1008, 1008, 0, 0, 0, 768, 0, 0], [784, 1008, 1008, 944, 0, 0, 0, 768, 0, 0], [784, 1008, 1008, 912, 0, 0, 0, 768, 0, 0], [784, 1008, 1008, 992, 0, 0, 0, 768, 0, 0], [784, 1008, 1008, 928, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_016.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original024_017.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0004_excludes (r := [1000, 944, 984, 0, 0, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed024_019.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst024_020.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_021.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst024_022.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_023.first_cover order) after

theorem typed_original_dispositions_24_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock24.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock24.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock24.extract 24 32).toList = [[784, 1008, 944, 976, 0, 0, 0, 768, 0, 0], [784, 1008, 944, 992, 0, 0, 0, 768, 0, 0], [784, 1008, 944, 960, 0, 0, 0, 768, 0, 0], [784, 1008, 912, 992, 0, 0, 0, 768, 0, 0], [784, 1008, 992, 992, 0, 0, 0, 768, 0, 0], [784, 1008, 992, 928, 0, 0, 0, 768, 0, 0], [784, 1008, 928, 960, 0, 0, 0, 768, 0, 0], [784, 944, 976, 992, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_024.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_025.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_026.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_027.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_028.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_029.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original024_030.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_031.first_cover order) after

#print axioms typed_original_dispositions_24_000
#print axioms typed_original_dispositions_24_008
#print axioms typed_original_dispositions_24_016
#print axioms typed_original_dispositions_24_024
end FiniteTopology.R865TenTargetReplay
