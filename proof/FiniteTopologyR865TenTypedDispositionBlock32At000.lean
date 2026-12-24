module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0804
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1068
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0584
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0404
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0372
public import FiniteTopologyR865TenSplitMixed032_005Terminal
public import FiniteTopologyR865TenOriginalFirstTwoWindow0103
public import FiniteTopologyR865TenOriginalFirstTwoWindow0066
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1520
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1300
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1472
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1176
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1072
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0348
public import FiniteTopologyR865TenOriginalFirstTwoWindow0104
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors026_047
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors031_100
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors037_064
public import FiniteTopologyR865OriginalTenGeometricDonors1704
public import FiniteTopologyR865OriginalTenGeometricDonors1688
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1588
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1636
public import FiniteTopologyR865TenOriginalFirstTwoWindow0062
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1540
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1624
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0028
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1548
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors003_081
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors032_031

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_32_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock32.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock32.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock32.extract 0 8).toList = [[896, 384, 384, 992, 992, 896, 896, 0, 0, 0], [896, 896, 1008, 1008, 896, 384, 384, 0, 0, 0], [896, 896, 384, 992, 992, 896, 384, 0, 0, 0], [800, 800, 800, 960, 960, 0, 768, 768, 0, 0], [800, 800, 800, 960, 992, 0, 768, 768, 0, 0], [800, 800, 800, 992, 992, 0, 768, 768, 0, 0], [832, 832, 832, 768, 960, 960, 0, 768, 0, 0], [1020, 1020, 896, 896, 896, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_000.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_001.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_002.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_003.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_004.excludes order after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed032_005.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0103_excludes (r := [832, 832, 832, 768, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0066_excludes (r := [1020, 1020, 896, 896, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_32_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock32.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock32.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock32.extract 8 16).toList = [[640, 1016, 1016, 896, 896, 896, 384, 0, 0, 0], [384, 640, 1008, 1008, 896, 896, 896, 0, 0, 0], [896, 1016, 1016, 896, 896, 384, 640, 0, 0, 0], [896, 640, 1008, 1008, 896, 896, 384, 0, 0, 0], [896, 384, 640, 992, 992, 896, 896, 0, 0, 0], [896, 896, 1008, 1008, 896, 384, 640, 0, 0, 0], [896, 896, 640, 992, 992, 896, 384, 0, 0, 0], [896, 896, 896, 992, 992, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_008.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_009.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_010.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_011.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_012.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_013.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_014.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_015.excludes order after

theorem typed_original_dispositions_32_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock32.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock32.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock32.extract 16 24).toList = [[832, 832, 832, 320, 960, 960, 0, 768, 0, 0], [1016, 1016, 1016, 896, 896, 896, 384, 0, 0, 0], [1016, 1016, 952, 896, 896, 896, 384, 0, 0, 0], [1016, 1016, 984, 896, 896, 896, 384, 0, 0, 0], [1016, 1016, 920, 896, 896, 896, 384, 0, 0, 0], [1016, 1016, 968, 896, 896, 896, 384, 0, 0, 0], [1016, 1016, 960, 896, 896, 896, 384, 0, 0, 0], [1016, 952, 984, 896, 896, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0104_excludes (r := [832, 832, 832, 320, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst032_017.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst032_018.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst032_019.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_020.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_021.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_022.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_023.excludes order after

theorem typed_original_dispositions_32_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock32.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock32.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock32.extract 24 32).toList = [[1016, 952, 968, 896, 896, 896, 384, 0, 0, 0], [1016, 952, 960, 896, 896, 896, 384, 0, 0, 0], [1016, 984, 1000, 896, 896, 896, 384, 0, 0, 0], [1016, 984, 936, 896, 896, 896, 384, 0, 0, 0], [1016, 984, 992, 896, 896, 896, 384, 0, 0, 0], [1016, 920, 992, 896, 896, 896, 384, 0, 0, 0], [384, 1008, 1008, 1008, 896, 896, 896, 0, 0, 0], [384, 1008, 1008, 944, 896, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0062_excludes (r := [1016, 952, 968, 896, 896, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_025.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_026.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0062_excludes (r := [1016, 984, 936, 896, 896, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_028.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_029.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst032_030.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst032_031.first_cover_on_original order) after

#print axioms typed_original_dispositions_32_000
#print axioms typed_original_dispositions_32_008
#print axioms typed_original_dispositions_32_016
#print axioms typed_original_dispositions_32_024
end FiniteTopology.R865TenTargetReplay
