module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1340
public import FiniteTopologyR865OriginalTenImmediateOrdTwo012
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1080
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1384
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1232
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1236
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0720
public import FiniteTopologyR865OriginalTenImmediateOrdTwo013
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0876
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1412
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1208
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1164
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1256
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0996
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1060
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0952
public import FiniteTopologyR865TenOriginalFirstTwoWindow0011
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0844
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0796

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_20_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock20.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock20.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock20.extract 64 72).toList = [[952, 1000, 976, 896, 384, 640, 384, 0, 0, 0], [384, 1008, 976, 992, 896, 384, 640, 0, 0, 0], [384, 1008, 976, 928, 896, 384, 640, 0, 0, 0], [952, 968, 1008, 896, 384, 640, 384, 0, 0, 0], [640, 1008, 1008, 1008, 896, 384, 384, 0, 0, 0], [640, 1008, 1008, 944, 896, 384, 384, 0, 0, 0], [640, 1008, 1008, 480, 896, 384, 384, 0, 0, 0], [640, 1008, 1008, 992, 896, 384, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_064.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo012_excludes (r := [384, 1008, 976, 992, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_066.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo012_excludes (r := [952, 968, 1008, 896, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo012_excludes (r := [640, 1008, 1008, 1008, 896, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo012_excludes (r := [640, 1008, 1008, 944, 896, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo012_excludes (r := [640, 1008, 1008, 480, 896, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_071.excludes order after

theorem typed_original_dispositions_20_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock20.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock20.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock20.extract 72 80).toList = [[640, 1008, 1008, 928, 896, 384, 384, 0, 0, 0], [640, 1008, 944, 976, 896, 384, 384, 0, 0, 0], [640, 1008, 944, 480, 896, 384, 384, 0, 0, 0], [640, 1008, 944, 992, 896, 384, 384, 0, 0, 0], [640, 1008, 944, 960, 896, 384, 384, 0, 0, 0], [984, 936, 1008, 896, 384, 640, 384, 0, 0, 0], [640, 384, 992, 992, 992, 896, 384, 0, 0, 0], [640, 384, 992, 992, 960, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_072.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo012_excludes (r := [640, 1008, 944, 976, 896, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo012_excludes (r := [640, 1008, 944, 480, 896, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_075.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_076.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo012_excludes (r := [984, 936, 1008, 896, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo012_excludes (r := [640, 384, 992, 992, 992, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_079.excludes order after

theorem typed_original_dispositions_20_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock20.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock20.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock20.extract 80 88).toList = [[384, 944, 976, 992, 896, 384, 640, 0, 0, 0], [640, 944, 976, 480, 896, 384, 384, 0, 0, 0], [640, 944, 976, 992, 896, 384, 384, 0, 0, 0], [384, 384, 992, 992, 992, 896, 640, 0, 0, 0], [384, 384, 992, 992, 960, 896, 640, 0, 0, 0], [896, 1008, 1008, 1008, 384, 640, 384, 0, 0, 0], [896, 1008, 1008, 944, 384, 640, 384, 0, 0, 0], [896, 1008, 1008, 464, 384, 640, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo013_excludes (r := [384, 944, 976, 992, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo013_excludes (r := [640, 944, 976, 480, 896, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_082.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo013_excludes (r := [384, 384, 992, 992, 992, 896, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_084.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_085.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_086.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_087.excludes order after

theorem typed_original_dispositions_20_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock20.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock20.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock20.extract 88 96).toList = [[896, 1008, 1008, 976, 384, 640, 384, 0, 0, 0], [896, 1008, 1008, 912, 384, 640, 384, 0, 0, 0], [896, 1008, 1008, 928, 384, 640, 384, 0, 0, 0], [896, 1008, 944, 464, 384, 640, 384, 0, 0, 0], [896, 1008, 944, 976, 384, 640, 384, 0, 0, 0], [896, 1008, 944, 992, 384, 640, 384, 0, 0, 0], [896, 1008, 944, 960, 384, 640, 384, 0, 0, 0], [896, 1008, 464, 928, 384, 640, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_088.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_089.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_090.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_091.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_092.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0011_excludes (r := [896, 1008, 944, 992, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_094.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original020_095.excludes order after

#print axioms typed_original_dispositions_20_064
#print axioms typed_original_dispositions_20_072
#print axioms typed_original_dispositions_20_080
#print axioms typed_original_dispositions_20_088
end FiniteTopology.R865TenTargetReplay
