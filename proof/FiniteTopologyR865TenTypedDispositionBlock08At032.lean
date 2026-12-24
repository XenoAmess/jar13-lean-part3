module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstTwoWindow0081
public import FiniteTopologyR865OriginalTenImmediateOrdTwo005
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0884
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0556
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0472
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0112
public import FiniteTopologyR865OriginalTenGeometricDonors0516
public import FiniteTopologyR865OriginalTenGeometricDonors0132
public import FiniteTopologyR865TenOriginalFirstTwoWindow0075
public import FiniteTopologyR865OriginalTenGeometricDonors0036
public import FiniteTopologyR865TenOriginalFirstTwoWindow0100
public import FiniteTopologyR865TenOriginalFirstTwoWindow0047
public import FiniteTopologyR865TenOriginalFirstTwoWindow0043
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0920
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0488
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0604
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0432
public import FiniteTopologyR865TenOriginalFirstCoverClosedImage008_058
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1012
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0532
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0536
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0140

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_08_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock08.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock08.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock08.extract 32 40).toList = [[800, 352, 544, 960, 960, 0, 0, 768, 0, 0], [1020, 1020, 448, 704, 320, 640, 0, 0, 0, 0], [640, 1016, 1016, 448, 704, 320, 0, 0, 0, 0], [320, 640, 1008, 1008, 448, 704, 0, 0, 0, 0], [704, 1016, 1016, 448, 320, 640, 0, 0, 0, 0], [400, 272, 992, 992, 0, 896, 640, 0, 0, 0], [400, 272, 992, 1008, 0, 896, 640, 0, 0, 0], [400, 272, 1008, 1008, 0, 896, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0081_excludes (r := [800, 352, 544, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo005_excludes (r := [1020, 1020, 448, 704, 320, 640, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo005_excludes (r := [640, 1016, 1016, 448, 704, 320, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo005_excludes (r := [320, 640, 1008, 1008, 448, 704, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_036.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo005_excludes (r := [400, 272, 992, 992, 0, 896, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_038.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_039.excludes order after

theorem typed_original_dispositions_08_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock08.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock08.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock08.extract 40 48).toList = [[704, 320, 1008, 1008, 448, 640, 0, 0, 0, 0], [416, 640, 288, 992, 992, 0, 896, 0, 0, 0], [448, 704, 1008, 1008, 320, 640, 0, 0, 0, 0], [800, 352, 96, 992, 992, 0, 0, 768, 0, 0], [800, 352, 96, 992, 928, 0, 0, 768, 0, 0], [800, 352, 96, 992, 960, 0, 0, 768, 0, 0], [800, 352, 96, 928, 928, 0, 0, 768, 0, 0], [800, 352, 96, 928, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_040.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_041.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_042.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_043.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0075_excludes (r := [800, 352, 96, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_045.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0100_excludes (r := [800, 352, 96, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0047_excludes (r := [800, 352, 96, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_08_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock08.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock08.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock08.extract 48 56).toList = [[800, 352, 96, 960, 960, 0, 0, 768, 0, 0], [1020, 1020, 448, 704, 320, 768, 0, 0, 0, 0], [768, 1016, 1016, 448, 704, 320, 0, 0, 0, 0], [320, 1016, 1016, 448, 704, 768, 0, 0, 0, 0], [320, 768, 1008, 1008, 448, 704, 0, 0, 0, 0], [704, 1016, 1016, 448, 320, 768, 0, 0, 0, 0], [400, 528, 992, 992, 0, 896, 640, 0, 0, 0], [400, 528, 992, 1008, 0, 896, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0043_excludes (r := [800, 352, 96, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo005_excludes (r := [1020, 1020, 448, 704, 320, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo005_excludes (r := [768, 1016, 1016, 448, 704, 320, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo005_excludes (r := [320, 1016, 1016, 448, 704, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo005_excludes (r := [320, 768, 1008, 1008, 448, 704, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_053.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo005_excludes (r := [400, 528, 992, 992, 0, 896, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_055.excludes order after

theorem typed_original_dispositions_08_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock08.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock08.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock08.extract 56 64).toList = [[400, 528, 1008, 1008, 0, 896, 640, 0, 0, 0], [704, 320, 1008, 1008, 448, 768, 0, 0, 0, 0], [416, 640, 544, 992, 992, 0, 896, 0, 0, 0], [448, 1016, 1016, 704, 320, 768, 0, 0, 0, 0], [448, 768, 1008, 1008, 704, 320, 0, 0, 0, 0], [448, 320, 1008, 1008, 704, 768, 0, 0, 0, 0], [416, 160, 544, 992, 992, 0, 896, 0, 0, 0], [400, 656, 992, 992, 0, 384, 768, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_056.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_057.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_058.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_059.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_060.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_061.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_062.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_063.excludes order after

#print axioms typed_original_dispositions_08_032
#print axioms typed_original_dispositions_08_040
#print axioms typed_original_dispositions_08_048
#print axioms typed_original_dispositions_08_056
end FiniteTopology.R865TenTargetReplay
