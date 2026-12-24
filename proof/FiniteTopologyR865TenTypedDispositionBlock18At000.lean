module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors011_005
public import FiniteTopologyR865OriginalTenGeometricDonors0160
public import FiniteTopologyR865OriginalTenGeometricDonors0268
public import FiniteTopologyR865OriginalTenGeometricDonors0060
public import FiniteTopologyR865TenOriginalFirstTwoWindow0085
public import FiniteTopologyR865TenOriginalFirstTwoWindow0097
public import FiniteTopologyR865OriginalTenGeometricDonors0444
public import FiniteTopologyR865OriginalTenGeometricDonors0228
public import FiniteTopologyR865OriginalTenGeometricDonors0324
public import FiniteTopologyR865TenOriginalFirstTwoWindow0009
public import FiniteTopologyR865OriginalTenGeometricDonors1128
public import FiniteTopologyR865OriginalTenGeometricDonors1328
public import FiniteTopologyR865OriginalTenGeometricDonors0232
public import FiniteTopologyR865OriginalTenGeometricDonors0368
public import FiniteTopologyR865OriginalTenGeometricDonors0104
public import FiniteTopologyR865OriginalTenGeometricDonors1048
public import FiniteTopologyR865OriginalTenGeometricDonors1512
public import FiniteTopologyR865TenOriginalFirstTwoWindow0013
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors009_087
public import FiniteTopologyR865OriginalTenGeometricDonors1440
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1044
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0996
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors025_066
public import FiniteTopologyR865OriginalTenGeometricDonors0740
public import FiniteTopologyR865OriginalTenGeometricDonors1460
public import FiniteTopologyR865OriginalTenGeometricDonors0532
public import FiniteTopologyR865OriginalTenGeometricDonors1500
public import FiniteTopologyR865OriginalTenGeometricDonors0676
public import FiniteTopologyR865OriginalTenGeometricDonors1012

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_18_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock18.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock18.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock18.extract 0 8).toList = [[816, 304, 1008, 1008, 0, 0, 0, 768, 0, 0], [816, 304, 1008, 976, 0, 0, 0, 768, 0, 0], [816, 304, 1008, 960, 0, 0, 0, 768, 0, 0], [816, 304, 976, 976, 0, 0, 0, 768, 0, 0], [816, 304, 976, 992, 0, 0, 0, 768, 0, 0], [816, 304, 976, 960, 0, 0, 0, 768, 0, 0], [816, 304, 960, 960, 0, 0, 0, 768, 0, 0], [912, 160, 1008, 1008, 0, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst018_000.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_001.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_002.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_003.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_004.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0085_excludes (r := [816, 304, 976, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0097_excludes (r := [816, 304, 960, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_007.first_cover order) after

theorem typed_original_dispositions_18_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock18.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock18.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock18.extract 8 16).toList = [[912, 160, 1008, 976, 0, 0, 896, 0, 0, 0], [912, 160, 1008, 992, 0, 0, 896, 0, 0, 0], [912, 160, 976, 992, 0, 0, 896, 0, 0, 0], [520, 1008, 1016, 0, 960, 448, 0, 0, 0, 0], [520, 1016, 1016, 0, 960, 448, 0, 0, 0, 0], [448, 528, 1008, 1008, 0, 960, 0, 0, 0, 0], [912, 48, 1008, 1008, 0, 0, 896, 0, 0, 0], [912, 48, 1008, 976, 0, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_008.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_009.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_010.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0009_excludes (r := [520, 1008, 1016, 0, 960, 448, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_012.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_013.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_014.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_015.first_cover order) after

theorem typed_original_dispositions_18_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock18.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock18.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock18.extract 16 24).toList = [[912, 48, 1008, 992, 0, 0, 896, 0, 0, 0], [912, 48, 976, 992, 0, 0, 896, 0, 0, 0], [912, 48, 992, 992, 0, 0, 896, 0, 0, 0], [1008, 1016, 1000, 0, 960, 448, 0, 0, 0, 0], [1008, 984, 1000, 0, 960, 448, 0, 0, 0, 0], [1016, 1016, 1000, 0, 960, 448, 0, 0, 0, 0], [1016, 1016, 992, 0, 960, 448, 0, 0, 0, 0], [1016, 984, 1000, 0, 960, 448, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_016.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_017.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_018.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_019.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0013_excludes (r := [1008, 984, 1000, 0, 960, 448, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst018_021.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_022.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original018_023.excludes order after

theorem typed_original_dispositions_18_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock18.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock18.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock18.extract 24 32).toList = [[1016, 984, 992, 0, 960, 448, 0, 0, 0, 0], [912, 1008, 1008, 1008, 0, 0, 896, 0, 0, 0], [912, 1008, 1008, 976, 0, 0, 896, 0, 0, 0], [912, 1008, 1008, 992, 0, 0, 896, 0, 0, 0], [912, 1008, 976, 992, 0, 0, 896, 0, 0, 0], [912, 1008, 992, 992, 0, 0, 896, 0, 0, 0], [912, 976, 992, 992, 0, 0, 896, 0, 0, 0], [408, 992, 1016, 0, 0, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original018_024.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst018_025.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_026.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_027.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_028.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_029.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_030.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_031.first_cover order) after

#print axioms typed_original_dispositions_18_000
#print axioms typed_original_dispositions_18_008
#print axioms typed_original_dispositions_18_016
#print axioms typed_original_dispositions_18_024
end FiniteTopology.R865TenTargetReplay
