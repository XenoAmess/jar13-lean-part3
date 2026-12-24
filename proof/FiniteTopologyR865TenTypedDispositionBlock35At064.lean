module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenImmediateOrdTwo023
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0656
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0640
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0216
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0252
public import FiniteTopologyR865TenOriginalFirstTwoWindow0078
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1100
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0736
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0340
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0164
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0272
public import FiniteTopologyR865TenOriginalFirstTwoWindow0123
public import FiniteTopologyR865OriginalTenImmediateOrdTwo024
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1496
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1396

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_35_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock35.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock35.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock35.extract 64 72).toList = [[768, 384, 384, 992, 992, 384, 640, 0, 0, 0], [272, 528, 992, 992, 0, 768, 768, 768, 0, 0], [272, 528, 992, 1008, 0, 768, 768, 768, 0, 0], [272, 528, 1008, 1008, 0, 768, 768, 768, 0, 0], [288, 544, 768, 960, 960, 0, 768, 768, 0, 0], [288, 544, 768, 960, 992, 0, 768, 768, 0, 0], [288, 544, 768, 992, 992, 0, 768, 768, 0, 0], [320, 576, 768, 768, 960, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo023_excludes (r := [768, 384, 384, 992, 992, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo023_excludes (r := [272, 528, 992, 992, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_066.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_067.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo023_excludes (r := [288, 544, 768, 960, 960, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_069.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_070.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0078_excludes (r := [320, 576, 768, 768, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_35_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock35.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock35.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock35.extract 72 80).toList = [[384, 384, 384, 992, 992, 640, 768, 0, 0, 0], [320, 576, 320, 320, 960, 960, 0, 768, 0, 0], [1020, 1020, 384, 640, 768, 384, 640, 0, 0, 0], [640, 1016, 1016, 384, 640, 768, 384, 0, 0, 0], [384, 640, 1008, 1008, 384, 640, 768, 0, 0, 0], [768, 1016, 1016, 384, 640, 384, 640, 0, 0, 0], [768, 640, 1008, 1008, 384, 640, 384, 0, 0, 0], [768, 384, 640, 992, 992, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo023_excludes (r := [384, 384, 384, 992, 992, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo023_excludes (r := [320, 576, 320, 320, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo023_excludes (r := [1020, 1020, 384, 640, 768, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo023_excludes (r := [640, 1016, 1016, 384, 640, 768, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo023_excludes (r := [384, 640, 1008, 1008, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_077.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_078.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_079.excludes order after

theorem typed_original_dispositions_35_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock35.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock35.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock35.extract 80 88).toList = [[640, 640, 1008, 1008, 384, 768, 384, 0, 0, 0], [640, 384, 640, 992, 992, 384, 768, 0, 0, 0], [288, 544, 288, 960, 960, 0, 768, 768, 0, 0], [288, 544, 288, 960, 992, 0, 768, 768, 0, 0], [288, 544, 288, 992, 992, 0, 768, 768, 0, 0], [320, 576, 768, 320, 960, 960, 0, 768, 0, 0], [320, 576, 320, 576, 960, 960, 0, 768, 0, 0], [1016, 1016, 1016, 384, 640, 768, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo023_excludes (r := [640, 640, 1008, 1008, 384, 768, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo023_excludes (r := [640, 384, 640, 992, 992, 384, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo023_excludes (r := [288, 544, 288, 960, 960, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_083.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_084.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0123_excludes (r := [320, 576, 768, 320, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo023_excludes (r := [320, 576, 320, 576, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo023_excludes (r := [1016, 1016, 1016, 384, 640, 768, 384, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_35_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock35.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock35.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock35.extract 88 96).toList = [[1016, 1016, 952, 384, 640, 768, 384, 0, 0, 0], [1016, 1016, 984, 384, 640, 768, 384, 0, 0, 0], [1016, 1016, 920, 384, 640, 768, 384, 0, 0, 0], [1016, 1016, 456, 384, 640, 768, 384, 0, 0, 0], [1016, 1016, 968, 384, 640, 768, 384, 0, 0, 0], [1016, 1016, 904, 384, 640, 768, 384, 0, 0, 0], [1016, 1016, 944, 384, 640, 768, 384, 0, 0, 0], [1016, 1016, 912, 384, 640, 768, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo023_excludes (r := [1016, 1016, 952, 384, 640, 768, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo023_excludes (r := [1016, 1016, 984, 384, 640, 768, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo023_excludes (r := [1016, 1016, 920, 384, 640, 768, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo024_excludes (r := [1016, 1016, 456, 384, 640, 768, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_092.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original035_093.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo024_excludes (r := [1016, 1016, 944, 384, 640, 768, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo024_excludes (r := [1016, 1016, 912, 384, 640, 768, 384, 0, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_35_064
#print axioms typed_original_dispositions_35_072
#print axioms typed_original_dispositions_35_080
#print axioms typed_original_dispositions_35_088
end FiniteTopology.R865TenTargetReplay
