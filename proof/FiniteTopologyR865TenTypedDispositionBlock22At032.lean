module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstTwoWindow0020
public import FiniteTopologyR865TenOriginalFirstTwoWindow0013
public import FiniteTopologyR865OriginalTenImmediateOrdTwo014
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1000
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0848
public import FiniteTopologyR865OriginalTenGeometricDonors1188
public import FiniteTopologyR865OriginalTenGeometricDonors0536
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0544
public import FiniteTopologyR865TenOriginalFirstTwoWindow0008
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0660
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0820
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0520
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0548
public import FiniteTopologyR865OriginalTenGeometricDonors0452
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0292
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0180
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0092
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0408
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0908
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0628
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0584
public import FiniteTopologyR865OriginalTenGeometricDonors1332
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0284
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0224
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0316
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0236
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0148

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_22_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock22.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock22.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock22.extract 32 40).toList = [[1016, 984, 1008, 448, 576, 640, 0, 0, 0, 0], [1016, 984, 992, 448, 576, 640, 0, 0, 0, 0], [1016, 984, 928, 448, 576, 640, 0, 0, 0, 0], [1016, 968, 1008, 448, 576, 640, 0, 0, 0, 0], [640, 1008, 1008, 992, 448, 576, 0, 0, 0, 0], [640, 1008, 1008, 864, 448, 576, 0, 0, 0, 0], [984, 1000, 1008, 448, 576, 640, 0, 0, 0, 0], [640, 1008, 976, 992, 448, 576, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0020_excludes (r := [1016, 984, 1008, 448, 576, 640, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0013_excludes (r := [1016, 984, 992, 448, 576, 640, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo014_excludes (r := [1016, 984, 928, 448, 576, 640, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_035.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_036.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo014_excludes (r := [640, 1008, 1008, 864, 448, 576, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric022_038.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric022_039.first_cover order) after

theorem typed_original_dispositions_22_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock22.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock22.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock22.extract 40 48).toList = [[640, 1008, 976, 864, 448, 576, 0, 0, 0, 0], [400, 992, 992, 1008, 0, 640, 768, 0, 0, 0], [400, 992, 992, 944, 0, 640, 768, 0, 0, 0], [400, 992, 992, 688, 0, 640, 768, 0, 0, 0], [400, 992, 1008, 1008, 0, 640, 768, 0, 0, 0], [400, 992, 1008, 944, 0, 640, 768, 0, 0, 0], [400, 992, 1008, 928, 0, 640, 768, 0, 0, 0], [400, 992, 1008, 688, 0, 640, 768, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_040.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0008_excludes (r := [400, 992, 992, 1008, 0, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_042.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo014_excludes (r := [400, 992, 992, 688, 0, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_044.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_045.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_046.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_047.excludes order after

theorem typed_original_dispositions_22_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock22.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock22.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock22.extract 48 56).toList = [[400, 992, 944, 976, 0, 640, 768, 0, 0, 0], [400, 992, 944, 960, 0, 640, 768, 0, 0, 0], [400, 992, 944, 848, 0, 640, 768, 0, 0, 0], [400, 992, 928, 848, 0, 640, 768, 0, 0, 0], [400, 992, 688, 848, 0, 640, 768, 0, 0, 0], [400, 1008, 1008, 1008, 0, 640, 768, 0, 0, 0], [400, 1008, 1008, 944, 0, 640, 768, 0, 0, 0], [400, 1008, 1008, 928, 0, 640, 768, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric022_048.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_049.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_050.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_051.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_052.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_053.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_054.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_055.excludes order after

theorem typed_original_dispositions_22_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock22.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock22.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock22.extract 56 64).toList = [[400, 1008, 1008, 688, 0, 640, 768, 0, 0, 0], [400, 1008, 944, 976, 0, 640, 768, 0, 0, 0], [400, 1008, 944, 960, 0, 640, 768, 0, 0, 0], [400, 1008, 944, 848, 0, 640, 768, 0, 0, 0], [400, 1008, 928, 960, 0, 640, 768, 0, 0, 0], [400, 1008, 928, 848, 0, 640, 768, 0, 0, 0], [400, 1008, 688, 848, 0, 640, 768, 0, 0, 0], [352, 544, 992, 992, 992, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_056.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric022_057.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric022_058.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_059.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_060.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_061.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_062.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original022_063.excludes order after

#print axioms typed_original_dispositions_22_032
#print axioms typed_original_dispositions_22_040
#print axioms typed_original_dispositions_22_048
#print axioms typed_original_dispositions_22_056
end FiniteTopology.R865TenTargetReplay
