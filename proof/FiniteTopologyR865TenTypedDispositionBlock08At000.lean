module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors0032
public import FiniteTopologyR865TenOriginalFirstTwoWindow0090
public import FiniteTopologyR865TenOriginalFirstTwoWindow0047
public import FiniteTopologyR865OriginalTenImmediateOrdTwo005
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1024
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0448
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0472
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0168
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0140
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0300
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0360
public import FiniteTopologyR865OriginalTenGeometricDonors1100
public import FiniteTopologyR865TenOriginalFirstTwoWindow0074
public import FiniteTopologyR865OriginalTenGeometricDonors0096
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0012
public import FiniteTopologyR865TenOriginalFirstTwoWindow0080
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0924
public import FiniteTopologyR865OriginalTenGeometricDonors1172
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0620
public import FiniteTopologyR865OriginalTenGeometricDonors0764
public import FiniteTopologyR865OriginalTenGeometricDonors0132
public import FiniteTopologyR865OriginalTenGeometricDonors1316
public import FiniteTopologyR865TenOriginalFirstTwoWindow0114
public import FiniteTopologyR865TenOriginalFirstTwoWindow0081

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_08_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock08.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock08.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock08.extract 0 8).toList = [[800, 352, 768, 992, 960, 0, 0, 768, 0, 0], [800, 352, 768, 928, 960, 0, 0, 768, 0, 0], [800, 352, 768, 960, 960, 0, 0, 768, 0, 0], [1020, 1020, 448, 704, 320, 576, 0, 0, 0, 0], [576, 1016, 1016, 448, 704, 320, 0, 0, 0, 0], [320, 576, 1008, 1008, 448, 704, 0, 0, 0, 0], [704, 1016, 1016, 448, 320, 576, 0, 0, 0, 0], [400, 144, 992, 992, 0, 896, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_000.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0090_excludes (r := [800, 352, 768, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0047_excludes (r := [800, 352, 768, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo005_excludes (r := [1020, 1020, 448, 704, 320, 576, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo005_excludes (r := [576, 1016, 1016, 448, 704, 320, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo005_excludes (r := [320, 576, 1008, 1008, 448, 704, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_006.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo005_excludes (r := [400, 144, 992, 992, 0, 896, 640, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_08_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock08.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock08.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock08.extract 8 16).toList = [[400, 144, 992, 1008, 0, 896, 640, 0, 0, 0], [400, 144, 1008, 1008, 0, 896, 640, 0, 0, 0], [704, 320, 1008, 1008, 448, 576, 0, 0, 0, 0], [416, 640, 160, 992, 992, 0, 896, 0, 0, 0], [400, 656, 992, 992, 0, 384, 640, 0, 0, 0], [400, 656, 992, 1008, 0, 384, 640, 0, 0, 0], [400, 656, 1008, 1008, 0, 384, 640, 0, 0, 0], [800, 352, 320, 992, 992, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_008.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_009.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_010.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_011.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_012.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_013.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_014.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_015.first_cover order) after

theorem typed_original_dispositions_08_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock08.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock08.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock08.extract 16 24).toList = [[800, 352, 320, 992, 928, 0, 0, 768, 0, 0], [800, 352, 320, 992, 960, 0, 0, 768, 0, 0], [800, 352, 320, 928, 928, 0, 0, 768, 0, 0], [800, 352, 320, 928, 960, 0, 0, 768, 0, 0], [800, 352, 320, 960, 960, 0, 0, 768, 0, 0], [392, 1008, 1016, 0, 896, 640, 768, 0, 0, 0], [392, 1016, 1016, 0, 896, 640, 768, 0, 0, 0], [400, 768, 992, 1008, 0, 896, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0074_excludes (r := [800, 352, 320, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_017.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_018.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0080_excludes (r := [800, 352, 320, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0047_excludes (r := [800, 352, 320, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_021.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_022.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_023.excludes order after

theorem typed_original_dispositions_08_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock08.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock08.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock08.extract 24 32).toList = [[400, 768, 1008, 1008, 0, 896, 640, 0, 0, 0], [416, 640, 768, 992, 992, 0, 896, 0, 0, 0], [896, 400, 992, 1008, 0, 640, 768, 0, 0, 0], [896, 400, 1008, 1008, 0, 640, 768, 0, 0, 0], [800, 352, 544, 992, 992, 0, 0, 768, 0, 0], [800, 352, 544, 992, 928, 0, 0, 768, 0, 0], [800, 352, 544, 992, 960, 0, 0, 768, 0, 0], [800, 352, 544, 928, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_024.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_025.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_026.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_027.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_028.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0114_excludes (r := [800, 352, 544, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_030.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0081_excludes (r := [800, 352, 544, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_08_000
#print axioms typed_original_dispositions_08_008
#print axioms typed_original_dispositions_08_016
#print axioms typed_original_dispositions_08_024
end FiniteTopology.R865TenTargetReplay
