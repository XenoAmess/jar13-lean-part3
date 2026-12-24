module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors1480
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors023_044
public import FiniteTopologyR865OriginalTenGeometricDonors1608
public import FiniteTopologyR865TenSplitMixed028_003Terminal
public import FiniteTopologyR865TenSplitMixed028_004Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors1404
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors026_003
public import FiniteTopologyR865OriginalTenGeometricDonors1140
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors026_006
public import FiniteTopologyR865OriginalTenGeometricDonors0796
public import FiniteTopologyR865OriginalTenGeometricDonors1544
public import FiniteTopologyR865OriginalTenGeometricDonors1168
public import FiniteTopologyR865TenSplitMixed028_012Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors0960
public import FiniteTopologyR865OriginalTenGeometricDonors0964
public import FiniteTopologyR865TenOriginalFirstTwoWindow0109
public import FiniteTopologyR865TenOriginalFirstTwoWindow0040
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1440
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1344
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0956
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0852
public import FiniteTopologyR865OriginalTenGeometricDonors1708
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0748
public import FiniteTopologyR865OriginalTenGeometricDonors0716
public import FiniteTopologyR865TenSplitMixed028_028Terminal
public import FiniteTopologyR865TenOriginalFirstTwoWindow0107
public import FiniteTopologyR865OriginalTenGeometricDonors0188

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_28_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock28.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock28.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock28.extract 0 8).toList = [[904, 1008, 1016, 0, 896, 896, 896, 0, 0, 0], [904, 1016, 1016, 0, 896, 896, 896, 0, 0, 0], [912, 896, 992, 1008, 0, 896, 896, 0, 0, 0], [912, 896, 1008, 1008, 0, 896, 896, 0, 0, 0], [928, 896, 896, 992, 992, 0, 896, 0, 0, 0], [904, 1008, 1016, 0, 896, 896, 384, 0, 0, 0], [904, 1016, 1016, 0, 896, 896, 384, 0, 0, 0], [912, 384, 992, 1008, 0, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_000.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst028_001.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_002.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed028_003.verified_original_disposition
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed028_004.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_005.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst028_006.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_007.first_cover order) after

theorem typed_original_dispositions_28_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock28.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock28.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock28.extract 8 16).toList = [[912, 384, 1008, 1008, 0, 896, 896, 0, 0, 0], [912, 896, 992, 1008, 0, 896, 384, 0, 0, 0], [912, 896, 1008, 1008, 0, 896, 384, 0, 0, 0], [928, 896, 384, 992, 992, 0, 896, 0, 0, 0], [864, 800, 800, 992, 992, 0, 0, 768, 0, 0], [864, 800, 800, 992, 928, 0, 0, 768, 0, 0], [864, 800, 800, 992, 960, 0, 0, 768, 0, 0], [864, 800, 800, 928, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst028_008.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_009.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_010.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_011.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed028_012.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_013.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_014.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0109_excludes (r := [864, 800, 800, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_28_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock28.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock28.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock28.extract 16 24).toList = [[864, 800, 800, 960, 960, 0, 0, 768, 0, 0], [1020, 1020, 960, 448, 448, 576, 0, 0, 0, 0], [576, 1016, 1016, 960, 448, 448, 0, 0, 0, 0], [448, 1016, 1016, 960, 448, 576, 0, 0, 0, 0], [448, 576, 1008, 1008, 960, 448, 0, 0, 0, 0], [448, 448, 1008, 1008, 960, 576, 0, 0, 0, 0], [960, 1016, 1016, 448, 448, 576, 0, 0, 0, 0], [912, 144, 992, 992, 0, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0109_excludes (r := [864, 800, 800, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0040_excludes (r := [1020, 1020, 960, 448, 448, 576, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_018.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_019.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_020.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_021.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_022.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original028_023.excludes order after

theorem typed_original_dispositions_28_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock28.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock28.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock28.extract 24 32).toList = [[912, 144, 992, 1008, 0, 896, 896, 0, 0, 0], [912, 144, 1008, 1008, 0, 896, 896, 0, 0, 0], [960, 448, 1008, 1008, 448, 576, 0, 0, 0, 0], [928, 896, 160, 992, 992, 0, 896, 0, 0, 0], [864, 352, 352, 992, 992, 0, 0, 768, 0, 0], [864, 352, 352, 992, 928, 0, 0, 768, 0, 0], [864, 352, 352, 928, 928, 0, 0, 768, 0, 0], [864, 352, 352, 928, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_024.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_025.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_026.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_027.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed028_028.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_029.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0107_excludes (r := [864, 352, 352, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric028_031.first_cover order) after

#print axioms typed_original_dispositions_28_000
#print axioms typed_original_dispositions_28_008
#print axioms typed_original_dispositions_28_016
#print axioms typed_original_dispositions_28_024
end FiniteTopology.R865TenTargetReplay
