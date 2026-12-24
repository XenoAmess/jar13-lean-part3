module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0280
public import FiniteTopologyR865OriginalTenImmediateOrdTwo014
public import FiniteTopologyR865OriginalTenGeometricDonors0632
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0264
public import FiniteTopologyR865OriginalTenGeometricDonors0536
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0352
public import FiniteTopologyR865OriginalTenGeometricDonors0080
public import FiniteTopologyR865TenOriginalFirstTwoWindow0053
public import FiniteTopologyR865OriginalTenGeometricDonors0172
public import FiniteTopologyR865TenOriginalFirstTwoWindow0094
public import FiniteTopologyR865TenOriginalFirstTwoWindow0104
public import FiniteTopologyR865TenOriginalFirstTwoWindow0115
public import FiniteTopologyR865TenOriginalFirstTwoWindow0086
public import FiniteTopologyR865TenOriginalFirstTwoWindow0121
public import FiniteTopologyR865TenOriginalFirstTwoWindow0007
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0408
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0236
public import FiniteTopologyR865TenOriginalFirstTwoWindow0071
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1368
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1208

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_22_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock22.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock22.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock22.extract 0 8).toList = [[304, 528, 960, 1008, 0, 0, 768, 768, 0, 0], [304, 528, 960, 992, 0, 0, 768, 768, 0, 0], [304, 528, 1008, 1008, 0, 0, 768, 768, 0, 0], [304, 528, 1008, 976, 0, 0, 768, 768, 0, 0], [304, 528, 1008, 992, 0, 0, 768, 768, 0, 0], [304, 528, 976, 992, 0, 0, 768, 768, 0, 0], [304, 528, 992, 992, 0, 0, 768, 768, 0, 0], [352, 544, 768, 992, 992, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_000.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo014_excludes (r := [304, 528, 960, 992, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric022_002.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_003.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric022_004.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_005.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_006.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric022_007.first_cover order) after

theorem typed_original_dispositions_22_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock22.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock22.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock22.extract 8 16).toList = [[352, 544, 768, 992, 928, 0, 0, 768, 0, 0], [352, 544, 768, 992, 960, 0, 0, 768, 0, 0], [352, 544, 768, 928, 960, 0, 0, 768, 0, 0], [352, 544, 768, 960, 960, 0, 0, 768, 0, 0], [352, 544, 544, 992, 992, 0, 0, 768, 0, 0], [352, 544, 544, 992, 928, 0, 0, 768, 0, 0], [352, 544, 544, 992, 960, 0, 0, 768, 0, 0], [352, 544, 544, 928, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0053_excludes (r := [352, 544, 768, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric022_009.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0094_excludes (r := [352, 544, 768, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0104_excludes (r := [352, 544, 768, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0115_excludes (r := [352, 544, 544, 992, 992, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0086_excludes (r := [352, 544, 544, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0121_excludes (r := [352, 544, 544, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo014_excludes (r := [352, 544, 544, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_22_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock22.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock22.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock22.extract 16 24).toList = [[352, 544, 544, 960, 960, 0, 0, 768, 0, 0], [1020, 1020, 448, 576, 640, 768, 0, 0, 0, 0], [768, 1016, 1016, 448, 576, 640, 0, 0, 0, 0], [640, 768, 1008, 1008, 448, 576, 0, 0, 0, 0], [160, 288, 544, 992, 992, 0, 896, 0, 0, 0], [448, 1016, 1016, 576, 640, 768, 0, 0, 0, 0], [400, 528, 992, 992, 0, 640, 768, 0, 0, 0], [400, 528, 992, 1008, 0, 640, 768, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo014_excludes (r := [352, 544, 544, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo014_excludes (r := [1020, 1020, 448, 576, 640, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo014_excludes (r := [768, 1016, 1016, 448, 576, 640, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo014_excludes (r := [640, 768, 1008, 1008, 448, 576, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo014_excludes (r := [160, 288, 544, 992, 992, 0, 896, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0007_excludes (r := [448, 1016, 1016, 576, 640, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo014_excludes (r := [400, 528, 992, 992, 0, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_023.excludes order after

theorem typed_original_dispositions_22_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock22.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock22.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock22.extract 24 32).toList = [[400, 528, 1008, 1008, 0, 640, 768, 0, 0, 0], [352, 544, 576, 992, 992, 0, 0, 768, 0, 0], [352, 544, 576, 992, 928, 0, 0, 768, 0, 0], [352, 544, 576, 928, 928, 0, 0, 768, 0, 0], [352, 544, 576, 928, 960, 0, 0, 768, 0, 0], [1016, 1016, 1008, 448, 576, 640, 0, 0, 0, 0], [1016, 1016, 976, 448, 576, 640, 0, 0, 0, 0], [1016, 1016, 848, 448, 576, 640, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_024.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0071_excludes (r := [352, 544, 576, 992, 992, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0053_excludes (r := [352, 544, 576, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo014_excludes (r := [352, 544, 576, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo014_excludes (r := [352, 544, 576, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_029.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_030.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo014_excludes (r := [1016, 1016, 848, 448, 576, 640, 0, 0, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_22_000
#print axioms typed_original_dispositions_22_008
#print axioms typed_original_dispositions_22_016
#print axioms typed_original_dispositions_22_024
end FiniteTopology.R865TenTargetReplay
