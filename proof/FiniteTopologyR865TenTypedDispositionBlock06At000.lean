module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenImmediateOrdTwo004
public import FiniteTopologyR865OriginalTenGeometricDonors0512
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0436
public import FiniteTopologyR865OriginalTenGeometricDonors0220
public import FiniteTopologyR865TenOriginalFirstTwoWindow0038
public import FiniteTopologyR865TenOriginalFirstTwoWindow0046
public import FiniteTopologyR865TenOriginalFirstTwoWindow0091
public import FiniteTopologyR865TenOriginalFirstTwoWindow0012
public import FiniteTopologyR865OriginalTenGeometricDonors0760
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0988
public import FiniteTopologyR865OriginalTenGeometricDonors0852
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0792
public import FiniteTopologyR865OriginalTenGeometricDonors0516
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0388
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0468
public import FiniteTopologyR865OriginalTenImmediateOrdTwo005
public import FiniteTopologyR865OriginalTenGeometricDonors0428

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_06_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock06.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock06.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock06.extract 0 8).toList = [[288, 576, 288, 928, 960, 0, 0, 768, 0, 0], [288, 576, 288, 960, 960, 0, 0, 768, 0, 0], [272, 544, 960, 1008, 0, 0, 768, 768, 0, 0], [272, 544, 1008, 1008, 0, 0, 768, 768, 0, 0], [272, 544, 1008, 976, 0, 0, 768, 768, 0, 0], [272, 544, 976, 992, 0, 0, 768, 768, 0, 0], [288, 576, 768, 992, 992, 0, 0, 768, 0, 0], [288, 576, 768, 992, 928, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo004_excludes (r := [288, 576, 288, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo004_excludes (r := [288, 576, 288, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo004_excludes (r := [272, 544, 960, 1008, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_003.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_004.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo004_excludes (r := [272, 544, 976, 992, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_006.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0038_excludes (r := [288, 576, 768, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_06_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock06.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock06.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock06.extract 8 16).toList = [[288, 576, 768, 928, 960, 0, 0, 768, 0, 0], [1020, 1020, 192, 768, 320, 640, 0, 0, 0, 0], [640, 1016, 1016, 192, 768, 320, 0, 0, 0, 0], [320, 640, 1008, 1008, 192, 768, 0, 0, 0, 0], [528, 272, 992, 992, 0, 384, 640, 0, 0, 0], [528, 272, 992, 1008, 0, 384, 640, 0, 0, 0], [528, 272, 1008, 1008, 0, 384, 640, 0, 0, 0], [96, 288, 576, 992, 992, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo004_excludes (r := [288, 576, 768, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo004_excludes (r := [1020, 1020, 192, 768, 320, 640, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo004_excludes (r := [640, 1016, 1016, 192, 768, 320, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo004_excludes (r := [320, 640, 1008, 1008, 192, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo004_excludes (r := [528, 272, 992, 992, 0, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo004_excludes (r := [528, 272, 992, 1008, 0, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo004_excludes (r := [528, 272, 1008, 1008, 0, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0046_excludes (r := [96, 288, 576, 992, 992, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_06_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock06.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock06.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock06.extract 16 24).toList = [[96, 288, 576, 992, 928, 0, 0, 768, 0, 0], [96, 288, 576, 928, 928, 0, 0, 768, 0, 0], [96, 288, 576, 928, 960, 0, 0, 768, 0, 0], [1016, 1016, 992, 192, 768, 320, 0, 0, 0, 0], [1016, 984, 992, 192, 768, 320, 0, 0, 0, 0], [1016, 1000, 1008, 192, 768, 320, 0, 0, 0, 0], [1016, 1000, 976, 192, 768, 320, 0, 0, 0, 0], [1016, 1000, 912, 192, 768, 320, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0091_excludes (r := [96, 288, 576, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo004_excludes (r := [96, 288, 576, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo004_excludes (r := [96, 288, 576, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0012_excludes (r := [1016, 1016, 992, 192, 768, 320, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_020.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_021.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_022.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_023.excludes order after

theorem typed_original_dispositions_06_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock06.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock06.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock06.extract 24 32).toList = [[984, 1000, 1008, 192, 768, 320, 0, 0, 0, 0], [320, 1008, 976, 992, 192, 768, 0, 0, 0, 0], [320, 1008, 976, 928, 192, 768, 0, 0, 0, 0], [320, 1008, 720, 928, 192, 768, 0, 0, 0, 0], [528, 992, 992, 976, 0, 384, 640, 0, 0, 0], [528, 992, 1008, 976, 0, 384, 640, 0, 0, 0], [528, 992, 1008, 960, 0, 384, 640, 0, 0, 0], [528, 992, 944, 976, 0, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_024.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_025.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_026.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo004_excludes (r := [320, 1008, 720, 928, 192, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo004_excludes (r := [528, 992, 992, 976, 0, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_029.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo005_excludes (r := [528, 992, 1008, 960, 0, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_031.first_cover order) after

#print axioms typed_original_dispositions_06_000
#print axioms typed_original_dispositions_06_008
#print axioms typed_original_dispositions_06_016
#print axioms typed_original_dispositions_06_024
end FiniteTopology.R865TenTargetReplay
