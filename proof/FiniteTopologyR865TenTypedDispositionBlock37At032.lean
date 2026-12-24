module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenImmediateOrdTwo026
public import FiniteTopologyR865OriginalTenImmediateOrdTwo027
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0700
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0864
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1076
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1136
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1012
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0420
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0220
public import FiniteTopologyR865OriginalTenGeometricDonors1412
public import FiniteTopologyR865OriginalTenGeometricDonors1076
public import FiniteTopologyR865OriginalTenGeometricDonors0748
public import FiniteTopologyR865OriginalTenGeometricDonors0812
public import FiniteTopologyR865OriginalTenGeometricDonors1744
public import FiniteTopologyR865OriginalTenGeometricDonors1676

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_37_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock37.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock37.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock37.extract 32 40).toList = [[984, 1016, 1000, 320, 576, 960, 0, 768, 0, 0], [984, 1000, 1008, 320, 576, 960, 0, 768, 0, 0], [768, 992, 992, 992, 992, 384, 640, 0, 0, 0], [768, 992, 992, 992, 928, 384, 640, 0, 0, 0], [768, 992, 992, 928, 928, 384, 640, 0, 0, 0], [768, 992, 992, 928, 960, 384, 640, 0, 0, 0], [944, 944, 960, 960, 384, 640, 768, 0, 0, 0], [768, 1016, 1016, 992, 992, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo026_excludes (r := [984, 1016, 1000, 320, 576, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo027_excludes (r := [984, 1000, 1008, 320, 576, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo027_excludes (r := [768, 992, 992, 992, 992, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo027_excludes (r := [768, 992, 992, 992, 928, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo027_excludes (r := [768, 992, 992, 928, 928, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original037_037.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original037_038.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo027_excludes (r := [768, 1016, 1016, 992, 992, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_37_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock37.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock37.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock37.extract 40 48).toList = [[1020, 1020, 768, 992, 992, 384, 640, 0, 0, 0], [992, 1016, 1016, 768, 992, 384, 640, 0, 0, 0], [944, 976, 944, 976, 384, 640, 768, 0, 0, 0], [944, 976, 944, 960, 384, 640, 768, 0, 0, 0], [944, 976, 992, 944, 384, 640, 768, 0, 0, 0], [944, 976, 992, 912, 384, 640, 768, 0, 0, 0], [944, 976, 928, 960, 384, 640, 768, 0, 0, 0], [768, 992, 928, 960, 928, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo027_excludes (r := [1020, 1020, 768, 992, 992, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo027_excludes (r := [992, 1016, 1016, 768, 992, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo027_excludes (r := [944, 976, 944, 976, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original037_043.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original037_044.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original037_045.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original037_046.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original037_047.excludes order after

theorem typed_original_dispositions_37_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock37.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock37.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock37.extract 48 56).toList = [[968, 1016, 1016, 320, 576, 960, 0, 768, 0, 0], [968, 1016, 1008, 320, 576, 960, 0, 768, 0, 0], [576, 976, 1008, 1008, 320, 960, 0, 768, 0, 0], [320, 576, 960, 960, 960, 960, 0, 768, 0, 0], [320, 576, 1008, 1008, 960, 960, 0, 768, 0, 0], [1020, 1020, 320, 576, 960, 960, 0, 768, 0, 0], [576, 1016, 1016, 320, 960, 960, 0, 768, 0, 0], [960, 1016, 1016, 320, 576, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo027_excludes (r := [968, 1016, 1016, 320, 576, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo027_excludes (r := [968, 1016, 1008, 320, 576, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo027_excludes (r := [576, 976, 1008, 1008, 320, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo027_excludes (r := [320, 576, 960, 960, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo027_excludes (r := [320, 576, 1008, 1008, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo027_excludes (r := [1020, 1020, 320, 576, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo027_excludes (r := [576, 1016, 1016, 320, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo027_excludes (r := [960, 1016, 1016, 320, 576, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_37_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock37.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock37.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock37.extract 56 64).toList = [[576, 960, 1008, 1008, 320, 960, 0, 768, 0, 0], [768, 928, 960, 928, 960, 384, 640, 0, 0, 0], [960, 960, 1008, 1008, 0, 0, 768, 768, 0, 0], [960, 960, 1008, 880, 0, 0, 768, 768, 0, 0], [960, 960, 880, 880, 0, 0, 768, 768, 0, 0], [960, 960, 880, 944, 0, 0, 768, 768, 0, 0], [1020, 1020, 0, 0, 960, 960, 768, 768, 0, 0], [960, 1016, 1016, 0, 0, 960, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo027_excludes (r := [576, 960, 1008, 1008, 320, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original037_057.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_058.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_059.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_060.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_061.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_062.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_063.first_cover order) after

#print axioms typed_original_dispositions_37_032
#print axioms typed_original_dispositions_37_040
#print axioms typed_original_dispositions_37_048
#print axioms typed_original_dispositions_37_056
end FiniteTopology.R865TenTargetReplay
