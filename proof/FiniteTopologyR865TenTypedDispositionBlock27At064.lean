module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenImmediateOrdTwo017
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0632
public import FiniteTopologyR865OriginalTenImmediateOrdTwo018
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0268
public import FiniteTopologyR865TenOriginalFirstTwoWindow0056
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0204
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1468
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1344
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1388
public import FiniteTopologyR865OriginalTenImmediateCollapse000
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1128

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_27_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock27.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock27.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock27.extract 64 72).toList = [[1020, 1020, 384, 640, 384, 640, 384, 0, 0, 0], [384, 1016, 1016, 384, 640, 384, 640, 0, 0, 0], [640, 1016, 1016, 384, 640, 384, 384, 0, 0, 0], [640, 384, 1008, 1008, 384, 640, 384, 0, 0, 0], [384, 384, 1008, 1008, 384, 640, 640, 0, 0, 0], [384, 640, 384, 992, 992, 384, 640, 0, 0, 0], [272, 272, 992, 992, 0, 768, 768, 768, 0, 0], [272, 272, 992, 1008, 0, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo017_excludes (r := [1020, 1020, 384, 640, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo017_excludes (r := [384, 1016, 1016, 384, 640, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo017_excludes (r := [640, 1016, 1016, 384, 640, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo017_excludes (r := [640, 384, 1008, 1008, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo017_excludes (r := [384, 384, 1008, 1008, 384, 640, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo017_excludes (r := [384, 640, 384, 992, 992, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo017_excludes (r := [272, 272, 992, 992, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo017_excludes (r := [272, 272, 992, 1008, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_27_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock27.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock27.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock27.extract 72 80).toList = [[272, 272, 1008, 1008, 0, 768, 768, 768, 0, 0], [288, 288, 768, 960, 960, 0, 768, 768, 0, 0], [288, 288, 768, 960, 992, 0, 768, 768, 0, 0], [288, 288, 768, 992, 992, 0, 768, 768, 0, 0], [320, 768, 320, 768, 960, 960, 0, 768, 0, 0], [288, 288, 288, 960, 960, 0, 768, 768, 0, 0], [288, 288, 288, 960, 992, 0, 768, 768, 0, 0], [288, 288, 288, 992, 992, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_072.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo018_excludes (r := [288, 288, 768, 960, 960, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo018_excludes (r := [288, 288, 768, 960, 992, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_075.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0056_excludes (r := [320, 768, 320, 768, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo018_excludes (r := [288, 288, 288, 960, 960, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo018_excludes (r := [288, 288, 288, 960, 992, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_079.excludes order after

theorem typed_original_dispositions_27_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock27.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock27.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock27.extract 80 88).toList = [[320, 320, 768, 320, 960, 960, 0, 768, 0, 0], [1016, 1016, 1016, 384, 640, 384, 640, 0, 0, 0], [1016, 1016, 952, 384, 640, 384, 640, 0, 0, 0], [1016, 1016, 920, 384, 640, 384, 640, 0, 0, 0], [1016, 1016, 424, 384, 640, 384, 640, 0, 0, 0], [1016, 1016, 936, 384, 640, 384, 640, 0, 0, 0], [1016, 1016, 904, 384, 640, 384, 640, 0, 0, 0], [1016, 952, 984, 384, 640, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0056_excludes (r := [320, 320, 768, 320, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo018_excludes (r := [1016, 1016, 1016, 384, 640, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo018_excludes (r := [1016, 1016, 952, 384, 640, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo018_excludes (r := [1016, 1016, 920, 384, 640, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo018_excludes (r := [1016, 1016, 424, 384, 640, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_085.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_086.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo018_excludes (r := [1016, 952, 984, 384, 640, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_27_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock27.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock27.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock27.extract 88 96).toList = [[1016, 952, 1000, 384, 640, 384, 640, 0, 0, 0], [1016, 952, 968, 384, 640, 384, 640, 0, 0, 0], [1016, 952, 720, 384, 640, 384, 640, 0, 0, 0], [1016, 952, 976, 384, 640, 384, 640, 0, 0, 0], [1016, 952, 960, 384, 640, 384, 640, 0, 0, 0], [1016, 920, 992, 384, 640, 384, 640, 0, 0, 0], [1016, 424, 720, 384, 640, 384, 640, 0, 0, 0], [1016, 424, 976, 384, 640, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo018_excludes (r := [1016, 952, 1000, 384, 640, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo018_excludes (r := [1016, 952, 968, 384, 640, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo018_excludes (r := [1016, 952, 720, 384, 640, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_091.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo018_excludes (r := [1016, 952, 960, 384, 640, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldCollapse000_excludes (r := [1016, 920, 992, 384, 640, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo018_excludes (r := [1016, 424, 720, 384, 640, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original027_095.excludes order after

#print axioms typed_original_dispositions_27_064
#print axioms typed_original_dispositions_27_072
#print axioms typed_original_dispositions_27_080
#print axioms typed_original_dispositions_27_088
end FiniteTopology.R865TenTargetReplay
