module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors0988
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0412
public import FiniteTopologyR865OriginalTenGeometricDonors0848
public import FiniteTopologyR865OriginalTenGeometricDonors0408
public import FiniteTopologyR865OriginalTenGeometricDonors1088
public import FiniteTopologyR865TenOriginalFirstTwoWindow0111
public import FiniteTopologyR865TenOriginalFirstTwoWindow0112
public import FiniteTopologyR865TenOriginalFirstTwoWindow0045
public import FiniteTopologyR865TenOriginalFirstTwoWindow0090
public import FiniteTopologyR865TenOriginalFirstTwoWindow0013
public import FiniteTopologyR865OriginalTenGeometricDonors1384
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0508
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0444
public import FiniteTopologyR865OriginalTenGeometricDonors0756
public import FiniteTopologyR865OriginalTenGeometricDonors0928
public import FiniteTopologyR865OriginalTenGeometricDonors0124
public import FiniteTopologyR865TenOriginalFirstTwoWindow0071
public import FiniteTopologyR865OriginalTenGeometricDonors0028
public import FiniteTopologyR865TenOriginalFirstTwoWindow0079
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors004_021
public import FiniteTopologyR865OriginalTenGeometricDonors1584
public import FiniteTopologyR865OriginalTenGeometricDonors1560
public import FiniteTopologyR865OriginalTenGeometricDonors1520
public import FiniteTopologyR865OriginalTenGeometricDonors1472
public import FiniteTopologyR865TenOriginalFirstTwoWindow0023
public import FiniteTopologyR865OriginalTenGeometricDonors1428
public import FiniteTopologyR865TenOriginalFirstTwoWindow0015
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1376
public import FiniteTopologyR865TenOriginalFirstTwoWindow0018

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_04_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock04.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock04.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock04.extract 0 8).toList = [[384, 144, 1008, 1008, 0, 896, 896, 0, 0, 0], [896, 144, 992, 1008, 0, 896, 384, 0, 0, 0], [896, 144, 1008, 1008, 0, 896, 384, 0, 0, 0], [896, 384, 160, 992, 992, 0, 896, 0, 0, 0], [800, 800, 320, 992, 992, 0, 0, 768, 0, 0], [800, 800, 320, 992, 928, 0, 0, 768, 0, 0], [800, 800, 320, 992, 960, 0, 0, 768, 0, 0], [800, 800, 320, 928, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_000.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_001.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_002.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_003.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_004.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0111_excludes (r := [800, 800, 320, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0112_excludes (r := [800, 800, 320, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0045_excludes (r := [800, 800, 320, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_04_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock04.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock04.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock04.extract 8 16).toList = [[800, 800, 320, 960, 960, 0, 0, 768, 0, 0], [520, 1008, 1016, 0, 896, 896, 384, 0, 0, 0], [520, 1016, 1016, 0, 896, 896, 384, 0, 0, 0], [384, 528, 992, 1008, 0, 896, 896, 0, 0, 0], [384, 528, 1008, 1008, 0, 896, 896, 0, 0, 0], [896, 528, 992, 1008, 0, 896, 384, 0, 0, 0], [896, 528, 1008, 1008, 0, 896, 384, 0, 0, 0], [896, 384, 544, 992, 992, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0090_excludes (r := [800, 800, 320, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0013_excludes (r := [520, 1008, 1016, 0, 896, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_010.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_011.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_012.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_013.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_014.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_015.first_cover order) after

theorem typed_original_dispositions_04_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock04.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock04.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock04.extract 16 24).toList = [[800, 800, 96, 992, 992, 0, 0, 768, 0, 0], [800, 800, 96, 992, 928, 0, 0, 768, 0, 0], [800, 800, 96, 992, 960, 0, 0, 768, 0, 0], [800, 800, 96, 928, 960, 0, 0, 768, 0, 0], [800, 800, 96, 960, 960, 0, 0, 768, 0, 0], [1008, 1016, 1016, 0, 896, 896, 384, 0, 0, 0], [1008, 1016, 952, 0, 896, 896, 384, 0, 0, 0], [1008, 1016, 984, 0, 896, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_016.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0071_excludes (r := [800, 800, 96, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_018.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0045_excludes (r := [800, 800, 96, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0079_excludes (r := [800, 800, 96, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst004_021.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_022.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_023.first_cover order) after

theorem typed_original_dispositions_04_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock04.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock04.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock04.extract 24 32).toList = [[1008, 1016, 920, 0, 896, 896, 384, 0, 0, 0], [1008, 1016, 968, 0, 896, 896, 384, 0, 0, 0], [1008, 1016, 456, 0, 896, 896, 384, 0, 0, 0], [1008, 952, 984, 0, 896, 896, 384, 0, 0, 0], [1008, 952, 968, 0, 896, 896, 384, 0, 0, 0], [1008, 952, 456, 0, 896, 896, 384, 0, 0, 0], [1008, 984, 1000, 0, 896, 896, 384, 0, 0, 0], [1008, 984, 936, 0, 896, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_024.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_025.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0023_excludes (r := [1008, 1016, 456, 0, 896, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_027.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_028.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0015_excludes (r := [1008, 952, 456, 0, 896, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_030.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0018_excludes (r := [1008, 984, 936, 0, 896, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_04_000
#print axioms typed_original_dispositions_04_008
#print axioms typed_original_dispositions_04_016
#print axioms typed_original_dispositions_04_024
end FiniteTopology.R865TenTargetReplay
