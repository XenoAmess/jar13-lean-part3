module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenImmediateOrdTwo008
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0456
public import FiniteTopologyR865TenOriginalFirstTwoWindow0125
public import FiniteTopologyR865TenOriginalFirstTwoWindow0007
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0144
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0392
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0396
public import FiniteTopologyR865OriginalTenGeometricDonors0748
public import FiniteTopologyR865TenOriginalFirstTwoWindow0084
public import FiniteTopologyR865OriginalTenGeometricDonors0860
public import FiniteTopologyR865TenOriginalFirstTwoWindow0067
public import FiniteTopologyR865TenOriginalFirstTwoWindow0093
public import FiniteTopologyR865TenOriginalFirstTwoWindow0105
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0332
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0308
public import FiniteTopologyR865TenOriginalFirstTwoWindow0115
public import FiniteTopologyR865TenOriginalFirstTwoWindow0050
public import FiniteTopologyR865TenOriginalFirstTwoWindow0066
public import FiniteTopologyR865TenOriginalFirstTwoWindow0076
public import FiniteTopologyR865TenOriginalFirstTwoWindow0124
public import FiniteTopologyR865TenOriginalFirstTwoWindow0058

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_14_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock14.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock14.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock14.extract 32 40).toList = [[144, 528, 992, 1008, 0, 896, 384, 0, 0, 0], [144, 528, 1008, 1008, 0, 896, 384, 0, 0, 0], [192, 1016, 1016, 448, 576, 768, 0, 0, 0, 0], [192, 768, 1008, 1008, 448, 576, 0, 0, 0, 0], [192, 576, 1008, 1008, 448, 768, 0, 0, 0, 0], [384, 160, 544, 992, 992, 0, 896, 0, 0, 0], [448, 1016, 1016, 192, 576, 768, 0, 0, 0, 0], [400, 528, 992, 992, 0, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo008_excludes (r := [144, 528, 992, 1008, 0, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_033.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo008_excludes (r := [192, 1016, 1016, 448, 576, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo008_excludes (r := [192, 768, 1008, 1008, 448, 576, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo008_excludes (r := [192, 576, 1008, 1008, 448, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0125_excludes (r := [384, 160, 544, 992, 992, 0, 896, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0007_excludes (r := [448, 1016, 1016, 192, 576, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo008_excludes (r := [400, 528, 992, 992, 0, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_14_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock14.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock14.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock14.extract 40 48).toList = [[400, 528, 992, 1008, 0, 384, 640, 0, 0, 0], [400, 528, 1008, 1008, 0, 384, 640, 0, 0, 0], [448, 576, 1008, 1008, 192, 768, 0, 0, 0, 0], [800, 320, 96, 992, 992, 0, 0, 768, 0, 0], [800, 320, 96, 992, 928, 0, 0, 768, 0, 0], [800, 320, 96, 992, 960, 0, 0, 768, 0, 0], [800, 320, 96, 928, 928, 0, 0, 768, 0, 0], [800, 320, 96, 928, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_040.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_041.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_042.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_043.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0084_excludes (r := [800, 320, 96, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_045.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0067_excludes (r := [800, 320, 96, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0093_excludes (r := [800, 320, 96, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_14_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock14.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock14.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock14.extract 48 56).toList = [[800, 320, 96, 960, 960, 0, 0, 768, 0, 0], [400, 144, 992, 992, 0, 640, 768, 0, 0, 0], [400, 144, 992, 1008, 0, 640, 768, 0, 0, 0], [400, 144, 1008, 1008, 0, 640, 768, 0, 0, 0], [352, 288, 576, 992, 992, 0, 0, 768, 0, 0], [352, 288, 576, 992, 928, 0, 0, 768, 0, 0], [352, 288, 576, 992, 960, 0, 0, 768, 0, 0], [352, 288, 576, 928, 928, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0105_excludes (r := [800, 320, 96, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo008_excludes (r := [400, 144, 992, 992, 0, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_050.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_051.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0115_excludes (r := [352, 288, 576, 992, 992, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0050_excludes (r := [352, 288, 576, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0066_excludes (r := [352, 288, 576, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo008_excludes (r := [352, 288, 576, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_14_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock14.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock14.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock14.extract 56 64).toList = [[352, 288, 576, 928, 960, 0, 0, 768, 0, 0], [352, 288, 576, 960, 960, 0, 0, 768, 0, 0], [352, 96, 544, 992, 992, 0, 0, 768, 0, 0], [352, 96, 544, 992, 928, 0, 0, 768, 0, 0], [352, 96, 544, 992, 960, 0, 0, 768, 0, 0], [352, 96, 544, 928, 928, 0, 0, 768, 0, 0], [352, 96, 544, 928, 960, 0, 0, 768, 0, 0], [352, 96, 544, 960, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo008_excludes (r := [352, 288, 576, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo008_excludes (r := [352, 288, 576, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0076_excludes (r := [352, 96, 544, 992, 992, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0084_excludes (r := [352, 96, 544, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0050_excludes (r := [352, 96, 544, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo008_excludes (r := [352, 96, 544, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0124_excludes (r := [352, 96, 544, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0058_excludes (r := [352, 96, 544, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_14_032
#print axioms typed_original_dispositions_14_040
#print axioms typed_original_dispositions_14_048
#print axioms typed_original_dispositions_14_056
end FiniteTopology.R865TenTargetReplay
