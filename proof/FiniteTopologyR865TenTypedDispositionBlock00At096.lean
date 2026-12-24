module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0296
public import FiniteTopologyR865OriginalTenImmediateOrdTwo000
public import FiniteTopologyR865OriginalTenImmediateOrdTwo001
public import FiniteTopologyR865OriginalTenGeometricDonors0420
public import FiniteTopologyR865OriginalTenGeometricDonors0340
public import FiniteTopologyR865OriginalTenGeometricDonors0220
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0052
public import FiniteTopologyR865TenOriginalFirstTwoWindow0125
public import FiniteTopologyR865TenOriginalFirstTwoWindow0126
public import FiniteTopologyR865OriginalTenGeometricDonors0572
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0056
public import FiniteTopologyR865OriginalTenGeometricDonors0124
public import FiniteTopologyR865TenOriginalFirstTwoWindow0091
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0752
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0188
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0244
public import FiniteTopologyR865TenOriginalFirstTwoWindow0044
public import FiniteTopologyR865TenOriginalFirstTwoWindow0067

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_00_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock00.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock00.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock00.extract 96 104).toList = [[272, 992, 880, 944, 0, 0, 768, 768, 0, 0], [272, 992, 880, 912, 0, 0, 768, 768, 0, 0], [272, 992, 880, 928, 0, 0, 768, 768, 0, 0], [272, 992, 848, 928, 0, 0, 768, 768, 0, 0], [288, 768, 992, 992, 992, 0, 0, 768, 0, 0], [288, 768, 992, 992, 928, 0, 0, 768, 0, 0], [288, 768, 992, 992, 960, 0, 0, 768, 0, 0], [288, 768, 992, 928, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_096.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo000_excludes (r := [272, 992, 880, 912, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo001_excludes (r := [272, 992, 880, 928, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo001_excludes (r := [272, 992, 848, 928, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_100.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_101.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_102.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_103.excludes order after

theorem typed_original_dispositions_00_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock00.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock00.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock00.extract 104 112).toList = [[288, 768, 992, 960, 960, 0, 0, 768, 0, 0], [288, 768, 928, 960, 960, 0, 0, 768, 0, 0], [272, 288, 960, 1008, 0, 0, 768, 768, 0, 0], [272, 288, 1008, 1008, 0, 0, 768, 768, 0, 0], [272, 288, 1008, 976, 0, 0, 768, 768, 0, 0], [272, 288, 976, 992, 0, 0, 768, 768, 0, 0], [288, 320, 768, 992, 992, 0, 0, 768, 0, 0], [288, 320, 768, 992, 928, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0125_excludes (r := [288, 768, 992, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0126_excludes (r := [288, 768, 928, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo001_excludes (r := [272, 288, 960, 1008, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_107.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_108.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo001_excludes (r := [272, 288, 976, 992, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_110.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0091_excludes (r := [288, 320, 768, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_00_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock00.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock00.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock00.extract 112 120).toList = [[288, 320, 768, 928, 960, 0, 0, 768, 0, 0], [136, 1008, 1016, 0, 384, 640, 768, 0, 0, 0], [136, 1016, 1016, 0, 384, 640, 768, 0, 0, 0], [144, 768, 992, 1008, 0, 384, 640, 0, 0, 0], [144, 768, 1008, 1008, 0, 384, 640, 0, 0, 0], [640, 144, 992, 1008, 0, 384, 768, 0, 0, 0], [640, 144, 1008, 1008, 0, 384, 768, 0, 0, 0], [288, 320, 544, 992, 992, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo001_excludes (r := [288, 320, 768, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo001_excludes (r := [136, 1008, 1016, 0, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_114.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo001_excludes (r := [144, 768, 992, 1008, 0, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_116.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo001_excludes (r := [640, 144, 992, 1008, 0, 384, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_118.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0044_excludes (r := [288, 320, 544, 992, 992, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_00_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock00.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock00.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock00.extract 120 128).toList = [[288, 320, 544, 992, 928, 0, 0, 768, 0, 0], [288, 320, 544, 992, 960, 0, 0, 768, 0, 0], [288, 320, 544, 928, 960, 0, 0, 768, 0, 0], [288, 320, 544, 960, 960, 0, 0, 768, 0, 0], [288, 544, 96, 992, 992, 0, 0, 768, 0, 0], [288, 544, 96, 992, 928, 0, 0, 768, 0, 0], [288, 544, 96, 992, 960, 0, 0, 768, 0, 0], [288, 544, 96, 928, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo001_excludes (r := [288, 320, 544, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo001_excludes (r := [288, 320, 544, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo001_excludes (r := [288, 320, 544, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo001_excludes (r := [288, 320, 544, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0044_excludes (r := [288, 544, 96, 992, 992, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo001_excludes (r := [288, 544, 96, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0067_excludes (r := [288, 544, 96, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo001_excludes (r := [288, 544, 96, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_00_096
#print axioms typed_original_dispositions_00_104
#print axioms typed_original_dispositions_00_112
#print axioms typed_original_dispositions_00_120
end FiniteTopology.R865TenTargetReplay
