module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenImmediateOrdTwo009
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0048
public import FiniteTopologyR865OriginalTenGeometricDonors1004
public import FiniteTopologyR865OriginalTenGeometricDonors0616
public import FiniteTopologyR865OriginalTenGeometricDonors0052
public import FiniteTopologyR865TenOriginalFirstTwoWindow0085
public import FiniteTopologyR865OriginalTenGeometricDonors0152
public import FiniteTopologyR865TenOriginalFirstTwoWindow0059
public import FiniteTopologyR865TenOriginalFirstTwoWindow0067
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0108
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0264
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0212
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0352
public import FiniteTopologyR865OriginalTenGeometricDonors1048
public import FiniteTopologyR865TenOriginalFirstTwoWindow0093
public import FiniteTopologyR865TenOriginalFirstTwoWindow0029
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1452
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1288
public import FiniteTopologyR865OriginalTenGeometricDonors1436
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1228
public import FiniteTopologyR865TenOriginalFirstTwoWindow0022
public import FiniteTopologyR865OriginalTenGeometricDonors1268
public import FiniteTopologyR865OriginalTenGeometricDonors1244
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1028
public import FiniteTopologyR865TenOriginalFirstTwoWindow0012

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_15_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock15.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock15.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock15.extract 0 8).toList = [[192, 1016, 1016, 448, 768, 768, 0, 0, 0, 0], [192, 768, 1008, 1008, 448, 768, 0, 0, 0, 0], [384, 544, 544, 992, 992, 0, 896, 0, 0, 0], [448, 1016, 1016, 192, 768, 768, 0, 0, 0, 0], [448, 768, 1008, 1008, 192, 768, 0, 0, 0, 0], [800, 96, 96, 992, 992, 0, 0, 768, 0, 0], [800, 96, 96, 992, 928, 0, 0, 768, 0, 0], [800, 96, 96, 992, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo009_excludes (r := [192, 1016, 1016, 448, 768, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo009_excludes (r := [192, 768, 1008, 1008, 448, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_002.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric015_003.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric015_004.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric015_005.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0085_excludes (r := [800, 96, 96, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric015_007.first_cover order) after

theorem typed_original_dispositions_15_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock15.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock15.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock15.extract 8 16).toList = [[800, 96, 96, 928, 928, 0, 0, 768, 0, 0], [800, 96, 96, 928, 960, 0, 0, 768, 0, 0], [800, 96, 96, 960, 960, 0, 0, 768, 0, 0], [304, 48, 960, 960, 0, 0, 768, 768, 0, 0], [304, 48, 960, 1008, 0, 0, 768, 768, 0, 0], [304, 48, 960, 976, 0, 0, 768, 768, 0, 0], [304, 48, 1008, 1008, 0, 0, 768, 768, 0, 0], [304, 48, 1008, 976, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0059_excludes (r := [800, 96, 96, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0067_excludes (r := [800, 96, 96, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0059_excludes (r := [800, 96, 96, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo009_excludes (r := [304, 48, 960, 960, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_012.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo009_excludes (r := [304, 48, 960, 976, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric015_014.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_015.excludes order after

theorem typed_original_dispositions_15_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock15.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock15.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock15.extract 16 24).toList = [[304, 48, 976, 976, 0, 0, 768, 768, 0, 0], [304, 48, 976, 992, 0, 0, 768, 768, 0, 0], [352, 96, 768, 992, 992, 0, 0, 768, 0, 0], [352, 96, 768, 992, 928, 0, 0, 768, 0, 0], [352, 96, 768, 928, 928, 0, 0, 768, 0, 0], [352, 96, 768, 928, 960, 0, 0, 768, 0, 0], [1016, 1016, 984, 448, 192, 768, 0, 0, 0, 0], [1016, 1016, 968, 448, 192, 768, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_016.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_017.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric015_018.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0085_excludes (r := [352, 96, 768, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0093_excludes (r := [352, 96, 768, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0029_excludes (r := [352, 96, 768, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_022.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_023.excludes order after

theorem typed_original_dispositions_15_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock15.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock15.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock15.extract 24 32).toList = [[1016, 1016, 976, 448, 192, 768, 0, 0, 0, 0], [1016, 1016, 720, 448, 192, 768, 0, 0, 0, 0], [1016, 984, 1000, 448, 192, 768, 0, 0, 0, 0], [1016, 984, 1008, 448, 192, 768, 0, 0, 0, 0], [1016, 984, 992, 448, 192, 768, 0, 0, 0, 0], [1016, 984, 864, 448, 192, 768, 0, 0, 0, 0], [1016, 1000, 976, 448, 192, 768, 0, 0, 0, 0], [1016, 1000, 720, 448, 192, 768, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric015_024.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_025.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0022_excludes (r := [1016, 984, 1000, 448, 192, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric015_027.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric015_028.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_029.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0012_excludes (r := [1016, 1000, 976, 448, 192, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo009_excludes (r := [1016, 1000, 720, 448, 192, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_15_000
#print axioms typed_original_dispositions_15_008
#print axioms typed_original_dispositions_15_016
#print axioms typed_original_dispositions_15_024
end FiniteTopology.R865TenTargetReplay
