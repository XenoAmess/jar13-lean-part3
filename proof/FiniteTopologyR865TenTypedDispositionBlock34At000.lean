module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors026_047
public import FiniteTopologyR865OriginalTenGeometricDonors1712
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0168
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0988
public import FiniteTopologyR865TenOriginalFirstTwoWindow0070
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1624
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1752
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors034_007
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1756
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0652
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1736
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1576
public import FiniteTopologyR865TenOriginalFirstTwoWindow0042
public import FiniteTopologyR865OriginalTenGeometricDonors1516
public import FiniteTopologyR865OriginalTenGeometricDonors1288
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1136
public import FiniteTopologyR865OriginalTenGeometricDonors1724
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1604
public import FiniteTopologyR865TenSplitMixed034_019Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors1412
public import FiniteTopologyR865OriginalTenGeometricDonors0564
public import FiniteTopologyR865OriginalTenGeometricDonors1688
public import FiniteTopologyR865OriginalTenGeometricDonors1744
public import FiniteTopologyR865OriginalTenGeometricDonors1700
public import FiniteTopologyR865OriginalTenGeometricDonors0660
public import FiniteTopologyR865OriginalTenGeometricDonors0680
public import FiniteTopologyR865OriginalTenGeometricDonors1740
public import FiniteTopologyR865OriginalTenGeometricDonors1628

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_34_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock34.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock34.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock34.extract 0 8).toList = [[1008, 1008, 1008, 944, 896, 896, 896, 0, 0, 0], [1008, 1008, 944, 944, 896, 896, 896, 0, 0, 0], [1008, 1008, 944, 976, 896, 896, 896, 0, 0, 0], [1020, 1020, 1008, 1008, 896, 896, 896, 0, 0, 0], [1008, 944, 976, 944, 896, 896, 896, 0, 0, 0], [1008, 944, 976, 992, 896, 896, 896, 0, 0, 0], [1000, 1016, 1016, 896, 992, 896, 896, 0, 0, 0], [896, 992, 992, 992, 992, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst034_000.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_001.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_002.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_003.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0070_excludes (r := [1008, 944, 976, 944, 896, 896, 896, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_005.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_006.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst034_007.first_cover_on_original order) after

theorem typed_original_dispositions_34_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock34.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock34.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock34.extract 8 16).toList = [[896, 1016, 1016, 992, 992, 896, 896, 0, 0, 0], [1020, 1020, 896, 992, 992, 896, 896, 0, 0, 0], [992, 1016, 1016, 896, 992, 896, 896, 0, 0, 0], [944, 976, 944, 976, 896, 896, 896, 0, 0, 0], [944, 976, 992, 944, 896, 896, 896, 0, 0, 0], [1008, 1008, 1008, 992, 960, 192, 0, 0, 0, 0], [1008, 1008, 992, 992, 960, 192, 0, 0, 0, 0], [1008, 1008, 992, 480, 960, 192, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_008.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_009.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_010.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_011.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0042_excludes (r := [944, 976, 992, 944, 896, 896, 896, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_013.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_014.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_015.first_cover order) after

theorem typed_original_dispositions_34_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock34.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock34.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock34.extract 16 24).toList = [[1008, 1008, 480, 736, 960, 192, 0, 0, 0, 0], [1000, 1016, 1016, 864, 992, 0, 0, 768, 0, 0], [1000, 1016, 1008, 864, 928, 0, 0, 768, 0, 0], [864, 992, 992, 992, 992, 0, 0, 768, 0, 0], [864, 992, 992, 992, 928, 0, 0, 768, 0, 0], [864, 992, 992, 928, 928, 0, 0, 768, 0, 0], [864, 992, 992, 928, 960, 0, 0, 768, 0, 0], [864, 1016, 1016, 992, 992, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_016.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_017.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_018.excludes order after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed034_019.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_020.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_021.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_022.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_023.first_cover order) after

theorem typed_original_dispositions_34_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock34.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock34.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock34.extract 24 32).toList = [[1020, 1020, 864, 992, 992, 0, 0, 768, 0, 0], [992, 1016, 1016, 864, 992, 0, 0, 768, 0, 0], [864, 992, 928, 928, 928, 0, 0, 768, 0, 0], [864, 992, 928, 960, 928, 0, 0, 768, 0, 0], [864, 1016, 1016, 992, 928, 0, 0, 768, 0, 0], [1020, 1020, 864, 992, 928, 0, 0, 768, 0, 0], [928, 1016, 1016, 864, 992, 0, 0, 768, 0, 0], [992, 1016, 1016, 864, 928, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_024.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_025.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_026.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_027.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_028.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_029.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_030.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_031.first_cover order) after

#print axioms typed_original_dispositions_34_000
#print axioms typed_original_dispositions_34_008
#print axioms typed_original_dispositions_34_016
#print axioms typed_original_dispositions_34_024
end FiniteTopology.R865TenTargetReplay
