module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0064
public import FiniteTopologyR865OriginalTenImmediateOrdTwo007
public import FiniteTopologyR865OriginalTenGeometricDonors0612
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0260
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0276
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0212
public import FiniteTopologyR865OriginalTenGeometricDonors0264
public import FiniteTopologyR865TenOriginalFirstTwoWindow0049
public import FiniteTopologyR865TenOriginalFirstTwoWindow0120
public import FiniteTopologyR865TenOriginalFirstTwoWindow0092
public import FiniteTopologyR865TenOriginalFirstTwoWindow0063
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0744
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0876
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0264
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0176
public import FiniteTopologyR865OriginalTenGeometricDonors1048
public import FiniteTopologyR865TenOriginalFirstTwoWindow0084
public import FiniteTopologyR865TenOriginalFirstTwoWindow0021
public import FiniteTopologyR865TenOriginalFirstTwoWindow0058
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0184
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0392
public import FiniteTopologyR865TenOriginalFirstTwoWindow0076
public import FiniteTopologyR865OriginalTenImmediateOrdTwo008

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_14_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock14.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock14.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock14.extract 0 8).toList = [[304, 272, 960, 1008, 0, 0, 768, 768, 0, 0], [304, 272, 960, 992, 0, 0, 768, 768, 0, 0], [304, 272, 1008, 1008, 0, 0, 768, 768, 0, 0], [304, 272, 1008, 976, 0, 0, 768, 768, 0, 0], [304, 272, 1008, 992, 0, 0, 768, 768, 0, 0], [304, 272, 976, 992, 0, 0, 768, 768, 0, 0], [304, 272, 992, 992, 0, 0, 768, 768, 0, 0], [352, 288, 768, 992, 992, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_000.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo007_excludes (r := [304, 272, 960, 992, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_002.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_003.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_004.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_005.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_006.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_007.first_cover order) after

theorem typed_original_dispositions_14_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock14.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock14.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock14.extract 8 16).toList = [[352, 288, 768, 992, 928, 0, 0, 768, 0, 0], [352, 288, 768, 992, 960, 0, 0, 768, 0, 0], [352, 288, 768, 928, 960, 0, 0, 768, 0, 0], [352, 288, 768, 960, 960, 0, 0, 768, 0, 0], [392, 1008, 1016, 0, 384, 640, 768, 0, 0, 0], [392, 1016, 1016, 0, 384, 640, 768, 0, 0, 0], [400, 768, 992, 1008, 0, 384, 640, 0, 0, 0], [400, 768, 1008, 1008, 0, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0049_excludes (r := [352, 288, 768, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0120_excludes (r := [352, 288, 768, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0092_excludes (r := [352, 288, 768, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0063_excludes (r := [352, 288, 768, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_012.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_013.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_014.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_015.excludes order after

theorem typed_original_dispositions_14_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock14.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock14.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock14.extract 16 24).toList = [[800, 320, 576, 992, 992, 0, 0, 768, 0, 0], [800, 320, 576, 992, 928, 0, 0, 768, 0, 0], [800, 320, 576, 992, 960, 0, 0, 768, 0, 0], [800, 320, 576, 928, 928, 0, 0, 768, 0, 0], [800, 320, 576, 928, 960, 0, 0, 768, 0, 0], [400, 384, 992, 1008, 0, 640, 768, 0, 0, 0], [400, 384, 1008, 1008, 0, 640, 768, 0, 0, 0], [352, 288, 544, 992, 992, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_016.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0084_excludes (r := [800, 320, 576, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0049_excludes (r := [800, 320, 576, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0021_excludes (r := [800, 320, 576, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0058_excludes (r := [800, 320, 576, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_021.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_022.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0076_excludes (r := [352, 288, 544, 992, 992, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_14_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock14.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock14.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock14.extract 24 32).toList = [[352, 288, 544, 992, 928, 0, 0, 768, 0, 0], [352, 288, 544, 992, 960, 0, 0, 768, 0, 0], [352, 288, 544, 928, 960, 0, 0, 768, 0, 0], [352, 288, 544, 960, 960, 0, 0, 768, 0, 0], [1020, 1020, 448, 192, 576, 768, 0, 0, 0, 0], [768, 1016, 1016, 448, 192, 576, 0, 0, 0, 0], [576, 1016, 1016, 448, 192, 768, 0, 0, 0, 0], [144, 528, 992, 992, 0, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0084_excludes (r := [352, 288, 544, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0049_excludes (r := [352, 288, 544, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo007_excludes (r := [352, 288, 544, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo008_excludes (r := [352, 288, 544, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo008_excludes (r := [1020, 1020, 448, 192, 576, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo008_excludes (r := [768, 1016, 1016, 448, 192, 576, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo008_excludes (r := [576, 1016, 1016, 448, 192, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo008_excludes (r := [144, 528, 992, 992, 0, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_14_000
#print axioms typed_original_dispositions_14_008
#print axioms typed_original_dispositions_14_016
#print axioms typed_original_dispositions_14_024
end FiniteTopology.R865TenTargetReplay
