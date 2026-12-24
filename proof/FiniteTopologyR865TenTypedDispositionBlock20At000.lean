module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0668
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0180
public import FiniteTopologyR865OriginalTenImmediateOrdTwo010
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0760
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0716
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0336
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0312
public import FiniteTopologyR865TenOriginalFirstTwoWindow0076
public import FiniteTopologyR865TenOriginalFirstTwoWindow0077
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1164
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0720
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0232
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0396
public import FiniteTopologyR865TenOriginalFirstTwoWindow0115
public import FiniteTopologyR865OriginalTenImmediateOrdTwo011
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1548
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1488

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_20_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock20.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock20.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock20.extract 0 8).toList = [[896, 384, 1008, 1008, 384, 640, 384, 0, 0, 0], [896, 384, 384, 992, 992, 384, 640, 0, 0, 0], [784, 272, 992, 992, 0, 768, 768, 768, 0, 0], [784, 272, 992, 1008, 0, 768, 768, 768, 0, 0], [784, 272, 1008, 1008, 0, 768, 768, 768, 0, 0], [800, 288, 768, 960, 960, 0, 768, 768, 0, 0], [800, 288, 768, 960, 992, 0, 768, 768, 0, 0], [800, 288, 768, 992, 992, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_000.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_001.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo010_excludes (r := [784, 272, 992, 992, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_003.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_004.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo010_excludes (r := [800, 288, 768, 960, 960, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_006.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_007.excludes order after

theorem typed_original_dispositions_20_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock20.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock20.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock20.extract 8 16).toList = [[832, 320, 768, 768, 960, 960, 0, 768, 0, 0], [832, 320, 320, 320, 960, 960, 0, 768, 0, 0], [1020, 1020, 896, 384, 640, 384, 640, 0, 0, 0], [640, 1016, 1016, 896, 384, 640, 384, 0, 0, 0], [384, 640, 1008, 1008, 896, 384, 640, 0, 0, 0], [640, 640, 1008, 1008, 896, 384, 384, 0, 0, 0], [640, 384, 640, 992, 992, 896, 384, 0, 0, 0], [896, 1016, 1016, 384, 640, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0076_excludes (r := [832, 320, 768, 768, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0077_excludes (r := [832, 320, 320, 320, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo010_excludes (r := [1020, 1020, 896, 384, 640, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo010_excludes (r := [640, 1016, 1016, 896, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo010_excludes (r := [384, 640, 1008, 1008, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo010_excludes (r := [640, 640, 1008, 1008, 896, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo010_excludes (r := [640, 384, 640, 992, 992, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_015.excludes order after

theorem typed_original_dispositions_20_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock20.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock20.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock20.extract 16 24).toList = [[896, 640, 1008, 1008, 384, 640, 384, 0, 0, 0], [896, 384, 640, 992, 992, 384, 640, 0, 0, 0], [800, 288, 288, 960, 960, 0, 768, 768, 0, 0], [800, 288, 288, 960, 992, 0, 768, 768, 0, 0], [800, 288, 288, 992, 992, 0, 768, 768, 0, 0], [832, 320, 768, 320, 960, 960, 0, 768, 0, 0], [1016, 1016, 1016, 896, 384, 640, 384, 0, 0, 0], [1016, 1016, 952, 896, 384, 640, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_016.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_017.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo010_excludes (r := [800, 288, 288, 960, 960, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_019.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_020.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0115_excludes (r := [832, 320, 768, 320, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo010_excludes (r := [1016, 1016, 1016, 896, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo010_excludes (r := [1016, 1016, 952, 896, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_20_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock20.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock20.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock20.extract 24 32).toList = [[1016, 1016, 984, 896, 384, 640, 384, 0, 0, 0], [1016, 1016, 920, 896, 384, 640, 384, 0, 0, 0], [1016, 1016, 936, 896, 384, 640, 384, 0, 0, 0], [1016, 1016, 1008, 896, 384, 640, 384, 0, 0, 0], [1016, 1016, 944, 896, 384, 640, 384, 0, 0, 0], [1016, 1016, 464, 896, 384, 640, 384, 0, 0, 0], [1016, 1016, 976, 896, 384, 640, 384, 0, 0, 0], [1016, 1016, 912, 896, 384, 640, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo010_excludes (r := [1016, 1016, 984, 896, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo011_excludes (r := [1016, 1016, 920, 896, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo011_excludes (r := [1016, 1016, 936, 896, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo011_excludes (r := [1016, 1016, 1008, 896, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo011_excludes (r := [1016, 1016, 944, 896, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo011_excludes (r := [1016, 1016, 464, 896, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_030.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_031.excludes order after

#print axioms typed_original_dispositions_20_000
#print axioms typed_original_dispositions_20_008
#print axioms typed_original_dispositions_20_016
#print axioms typed_original_dispositions_20_024
end FiniteTopology.R865TenTargetReplay
