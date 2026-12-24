module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0156
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0064
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0040
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0120
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0076
public import FiniteTopologyR865OriginalTenImmediateOrdTwo014
public import FiniteTopologyR865OriginalTenImmediateOrdTwo015
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1568
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1516
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1520
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1504
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1320
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1412
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1456
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1208

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_22_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock22.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock22.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock22.extract 64 72).toList = [[352, 544, 992, 992, 928, 0, 0, 768, 0, 0], [352, 544, 992, 992, 960, 0, 0, 768, 0, 0], [352, 544, 992, 928, 928, 0, 0, 768, 0, 0], [352, 544, 992, 928, 960, 0, 0, 768, 0, 0], [352, 544, 992, 960, 960, 0, 0, 768, 0, 0], [352, 544, 928, 928, 960, 0, 0, 768, 0, 0], [352, 544, 928, 960, 960, 0, 0, 768, 0, 0], [352, 544, 960, 960, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_064.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_065.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_066.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_067.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_068.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo014_excludes (r := [352, 544, 928, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo014_excludes (r := [352, 544, 928, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo014_excludes (r := [352, 544, 960, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_22_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock22.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock22.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock22.extract 72 80).toList = [[1008, 1008, 1008, 1008, 896, 384, 640, 0, 0, 0], [1008, 1008, 1008, 944, 896, 384, 640, 0, 0, 0], [1008, 1008, 1008, 992, 896, 384, 640, 0, 0, 0], [1008, 1008, 1008, 928, 896, 384, 640, 0, 0, 0], [1008, 1008, 944, 944, 896, 384, 640, 0, 0, 0], [1008, 1008, 944, 976, 896, 384, 640, 0, 0, 0], [1008, 1008, 944, 992, 896, 384, 640, 0, 0, 0], [1008, 1008, 944, 928, 896, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo014_excludes (r := [1008, 1008, 1008, 1008, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo015_excludes (r := [1008, 1008, 1008, 944, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo015_excludes (r := [1008, 1008, 1008, 992, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_075.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo015_excludes (r := [1008, 1008, 944, 944, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo015_excludes (r := [1008, 1008, 944, 976, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo015_excludes (r := [1008, 1008, 944, 992, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_079.excludes order after

theorem typed_original_dispositions_22_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock22.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock22.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock22.extract 80 88).toList = [[1008, 1008, 944, 960, 896, 384, 640, 0, 0, 0], [1008, 1008, 992, 992, 896, 384, 640, 0, 0, 0], [1008, 1008, 992, 928, 896, 384, 640, 0, 0, 0], [1008, 1008, 928, 928, 896, 384, 640, 0, 0, 0], [1008, 1008, 928, 960, 896, 384, 640, 0, 0, 0], [1020, 1020, 1008, 1008, 896, 384, 640, 0, 0, 0], [1008, 944, 944, 992, 896, 384, 640, 0, 0, 0], [1008, 944, 944, 960, 896, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_080.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo015_excludes (r := [1008, 1008, 992, 992, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_082.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_083.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_084.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo015_excludes (r := [1020, 1020, 1008, 1008, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo015_excludes (r := [1008, 944, 944, 992, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo015_excludes (r := [1008, 944, 944, 960, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_22_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock22.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock22.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock22.extract 88 96).toList = [[1008, 944, 976, 944, 896, 384, 640, 0, 0, 0], [1008, 944, 976, 992, 896, 384, 640, 0, 0, 0], [1008, 944, 976, 928, 896, 384, 640, 0, 0, 0], [1008, 944, 992, 992, 896, 384, 640, 0, 0, 0], [1008, 944, 992, 928, 896, 384, 640, 0, 0, 0], [1008, 944, 992, 960, 896, 384, 640, 0, 0, 0], [1008, 944, 960, 928, 896, 384, 640, 0, 0, 0], [1008, 944, 960, 960, 896, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo015_excludes (r := [1008, 944, 976, 944, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo015_excludes (r := [1008, 944, 976, 992, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_090.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo015_excludes (r := [1008, 944, 992, 992, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_092.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo015_excludes (r := [1008, 944, 992, 960, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_094.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo015_excludes (r := [1008, 944, 960, 960, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_22_064
#print axioms typed_original_dispositions_22_072
#print axioms typed_original_dispositions_22_080
#print axioms typed_original_dispositions_22_088
end FiniteTopology.R865TenTargetReplay
