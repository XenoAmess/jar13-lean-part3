module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenImmediateOrdTwo025
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1040
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1244
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0808
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0488
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0180
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0696
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0428
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0640
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0560
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0732
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0612
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0040
public import FiniteTopologyR865OriginalTenImmediateOrdTwo026
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0324
public import FiniteTopologyR865OriginalTenGeometricDonors1292
public import FiniteTopologyR865OriginalTenGeometricDonors1152
public import FiniteTopologyR865OriginalTenGeometricDonors0732

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_36_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock36.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock36.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock36.extract 0 8).toList = [[768, 1008, 1008, 928, 384, 640, 384, 0, 0, 0], [768, 1008, 944, 464, 384, 640, 384, 0, 0, 0], [768, 1008, 944, 976, 384, 640, 384, 0, 0, 0], [768, 1008, 944, 992, 384, 640, 384, 0, 0, 0], [768, 1008, 944, 960, 384, 640, 384, 0, 0, 0], [984, 1000, 944, 384, 640, 768, 384, 0, 0, 0], [768, 1008, 464, 928, 384, 640, 384, 0, 0, 0], [768, 1008, 976, 928, 384, 640, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo025_excludes (r := [768, 1008, 1008, 928, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo025_excludes (r := [768, 1008, 944, 464, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_002.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo025_excludes (r := [768, 1008, 944, 992, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo025_excludes (r := [768, 1008, 944, 960, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_005.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo025_excludes (r := [768, 1008, 464, 928, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_007.excludes order after

theorem typed_original_dispositions_36_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock36.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock36.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock36.extract 8 16).toList = [[768, 384, 992, 992, 992, 384, 640, 0, 0, 0], [768, 384, 992, 992, 928, 384, 640, 0, 0, 0], [768, 384, 992, 992, 960, 384, 640, 0, 0, 0], [384, 944, 976, 992, 384, 640, 768, 0, 0, 0], [768, 384, 992, 928, 960, 384, 640, 0, 0, 0], [768, 944, 992, 464, 384, 640, 384, 0, 0, 0], [768, 944, 992, 976, 384, 640, 384, 0, 0, 0], [288, 544, 960, 960, 960, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo025_excludes (r := [768, 384, 992, 992, 992, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_009.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo025_excludes (r := [768, 384, 992, 992, 960, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_011.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_012.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo025_excludes (r := [768, 944, 992, 464, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo025_excludes (r := [768, 944, 992, 976, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo025_excludes (r := [288, 544, 960, 960, 960, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_36_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock36.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock36.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock36.extract 16 24).toList = [[288, 544, 960, 960, 992, 0, 768, 768, 0, 0], [288, 544, 960, 960, 864, 0, 768, 768, 0, 0], [288, 544, 960, 992, 992, 0, 768, 768, 0, 0], [288, 544, 960, 992, 864, 0, 768, 768, 0, 0], [288, 544, 960, 864, 928, 0, 768, 768, 0, 0], [288, 544, 992, 992, 992, 0, 768, 768, 0, 0], [288, 544, 992, 992, 864, 0, 768, 768, 0, 0], [288, 544, 992, 864, 928, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_016.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_017.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_018.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_019.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo025_excludes (r := [288, 544, 960, 864, 928, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_021.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_022.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo025_excludes (r := [288, 544, 992, 864, 928, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_36_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock36.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock36.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock36.extract 24 32).toList = [[320, 576, 768, 960, 960, 960, 0, 768, 0, 0], [384, 384, 992, 992, 992, 640, 768, 0, 0, 0], [384, 384, 992, 992, 928, 640, 768, 0, 0, 0], [384, 384, 992, 928, 960, 640, 768, 0, 0, 0], [320, 576, 320, 960, 960, 960, 0, 768, 0, 0], [1020, 1020, 0, 0, 768, 768, 768, 768, 0, 0], [768, 1016, 1016, 0, 0, 768, 768, 768, 0, 0], [768, 768, 1008, 1008, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_024.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo025_excludes (r := [384, 384, 992, 992, 992, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo026_excludes (r := [384, 384, 992, 992, 928, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_027.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo026_excludes (r := [320, 576, 320, 960, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_029.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_030.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_031.first_cover order) after

#print axioms typed_original_dispositions_36_000
#print axioms typed_original_dispositions_36_008
#print axioms typed_original_dispositions_36_016
#print axioms typed_original_dispositions_36_024
end FiniteTopology.R865TenTargetReplay
