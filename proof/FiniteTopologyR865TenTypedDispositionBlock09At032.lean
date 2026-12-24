module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors0132
public import FiniteTopologyR865OriginalTenImmediateOrdTwo006
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1396
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1316
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1380
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1132
public import FiniteTopologyR865OriginalTenImmediateCollapse000
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1120
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0832
public import FiniteTopologyR865TenOriginalFirstTwoWindow0016
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0940
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0896
public import FiniteTopologyR865OriginalTenGeometricDonors0604
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0576
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0476
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0124
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0140
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0104
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0004
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0080
public import FiniteTopologyR865OriginalTenGeometricDonors1104
public import FiniteTopologyR865OriginalTenGeometricDonors0692

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_09_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock09.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock09.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock09.extract 32 40).toList = [[352, 608, 768, 928, 960, 0, 0, 768, 0, 0], [1016, 1016, 1016, 448, 704, 768, 0, 0, 0, 0], [1016, 1016, 984, 448, 704, 768, 0, 0, 0, 0], [1016, 1016, 1000, 448, 704, 768, 0, 0, 0, 0], [1016, 1016, 968, 448, 704, 768, 0, 0, 0, 0], [1016, 1016, 992, 448, 704, 768, 0, 0, 0, 0], [1016, 1016, 864, 448, 704, 768, 0, 0, 0, 0], [1016, 984, 1000, 448, 704, 768, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric009_032.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo006_excludes (r := [1016, 1016, 1016, 448, 704, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo006_excludes (r := [1016, 1016, 984, 448, 704, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo006_excludes (r := [1016, 1016, 1000, 448, 704, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_036.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_037.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_038.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo006_excludes (r := [1016, 984, 1000, 448, 704, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_09_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock09.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock09.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock09.extract 40 48).toList = [[1016, 984, 992, 448, 704, 768, 0, 0, 0, 0], [1016, 984, 864, 448, 704, 768, 0, 0, 0, 0], [1016, 1000, 1008, 448, 704, 768, 0, 0, 0, 0], [1016, 1000, 976, 448, 704, 768, 0, 0, 0, 0], [768, 1008, 1008, 1008, 448, 704, 0, 0, 0, 0], [768, 1008, 1008, 976, 448, 704, 0, 0, 0, 0], [984, 1000, 1008, 448, 704, 768, 0, 0, 0, 0], [768, 1008, 976, 992, 448, 704, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_040.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo006_excludes (r := [1016, 984, 864, 448, 704, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldCollapse000_excludes (r := [1016, 1000, 1008, 448, 704, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo006_excludes (r := [1016, 1000, 976, 448, 704, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo006_excludes (r := [768, 1008, 1008, 1008, 448, 704, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_045.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_046.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_047.excludes order after

theorem typed_original_dispositions_09_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock09.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock09.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock09.extract 48 56).toList = [[704, 1008, 1008, 1008, 448, 768, 0, 0, 0, 0], [704, 1008, 1008, 976, 448, 768, 0, 0, 0, 0], [704, 1008, 1008, 992, 448, 768, 0, 0, 0, 0], [704, 1008, 1008, 864, 448, 768, 0, 0, 0, 0], [704, 1008, 976, 992, 448, 768, 0, 0, 0, 0], [704, 1008, 976, 864, 448, 768, 0, 0, 0, 0], [416, 544, 992, 992, 992, 0, 896, 0, 0, 0], [352, 608, 992, 992, 992, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0016_excludes (r := [704, 1008, 1008, 1008, 448, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_049.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_050.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_051.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric009_052.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_053.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_054.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_055.excludes order after

theorem typed_original_dispositions_09_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock09.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock09.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock09.extract 56 64).toList = [[352, 608, 992, 992, 928, 0, 0, 768, 0, 0], [352, 608, 992, 928, 928, 0, 0, 768, 0, 0], [352, 608, 992, 928, 960, 0, 0, 768, 0, 0], [352, 608, 928, 928, 928, 0, 0, 768, 0, 0], [352, 608, 928, 960, 928, 0, 0, 768, 0, 0], [1008, 1008, 976, 992, 192, 768, 0, 0, 0, 0], [1008, 976, 992, 976, 192, 768, 0, 0, 0, 0], [1008, 976, 992, 464, 192, 768, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_056.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_057.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_058.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_059.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original009_060.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric009_061.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric009_062.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric009_063.first_cover order) after

#print axioms typed_original_dispositions_09_032
#print axioms typed_original_dispositions_09_040
#print axioms typed_original_dispositions_09_048
#print axioms typed_original_dispositions_09_056
end FiniteTopology.R865TenTargetReplay
