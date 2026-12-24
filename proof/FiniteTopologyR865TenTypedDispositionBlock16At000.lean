module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1256
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1060
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0840
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1736
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0324
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1684
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1644
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1704
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0576
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1648
public import FiniteTopologyR865TenOriginalFirstTwoWindow0071
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1596
public import FiniteTopologyR865TenSplitMixed016_013Terminal
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1096
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0920
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0812
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1732
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0384
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1708
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0628
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1652
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1628
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1592
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0440
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1632
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0068
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1696
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1672
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1640
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1572
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1544

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_16_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock16.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock16.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock16.extract 0 8).toList = [[800, 960, 992, 992, 992, 0, 768, 768, 0, 0], [800, 960, 992, 992, 864, 0, 768, 768, 0, 0], [800, 960, 992, 864, 864, 0, 768, 768, 0, 0], [800, 960, 992, 864, 928, 0, 768, 768, 0, 0], [800, 1016, 1016, 960, 992, 0, 768, 768, 0, 0], [1020, 1020, 800, 960, 992, 0, 768, 768, 0, 0], [992, 1016, 1016, 800, 960, 0, 768, 768, 0, 0], [784, 976, 1008, 1008, 0, 960, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_000.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_001.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_002.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_003.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_004.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_005.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_006.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_007.excludes order after

theorem typed_original_dispositions_16_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock16.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock16.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock16.extract 8 16).toList = [[960, 1016, 1016, 800, 992, 0, 768, 768, 0, 0], [800, 960, 864, 928, 864, 0, 768, 768, 0, 0], [912, 1016, 1016, 832, 768, 960, 0, 768, 0, 0], [912, 1016, 1000, 832, 768, 960, 0, 768, 0, 0], [832, 912, 1008, 1008, 768, 960, 0, 768, 0, 0], [800, 992, 992, 992, 992, 0, 768, 768, 0, 0], [800, 992, 992, 992, 864, 0, 768, 768, 0, 0], [800, 992, 992, 864, 864, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_008.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_009.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_010.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0071_excludes (r := [912, 1016, 1000, 832, 768, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_012.excludes order after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed016_013.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_014.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_015.excludes order after

theorem typed_original_dispositions_16_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock16.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock16.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock16.extract 16 24).toList = [[800, 992, 992, 864, 928, 0, 768, 768, 0, 0], [800, 1016, 1016, 992, 992, 0, 768, 768, 0, 0], [1020, 1020, 800, 992, 992, 0, 768, 768, 0, 0], [992, 1016, 1016, 800, 992, 0, 768, 768, 0, 0], [800, 992, 864, 928, 864, 0, 768, 768, 0, 0], [976, 1016, 1016, 832, 768, 960, 0, 768, 0, 0], [976, 1016, 1000, 832, 768, 960, 0, 768, 0, 0], [832, 976, 1008, 1008, 768, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_016.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_017.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_018.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_019.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_020.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_021.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_022.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_023.excludes order after

theorem typed_original_dispositions_16_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock16.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock16.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock16.extract 24 32).toList = [[832, 768, 960, 960, 960, 960, 0, 768, 0, 0], [832, 768, 1008, 1008, 960, 960, 0, 768, 0, 0], [1020, 1020, 832, 768, 960, 960, 0, 768, 0, 0], [768, 1016, 1016, 832, 960, 960, 0, 768, 0, 0], [832, 1016, 1016, 768, 960, 960, 0, 768, 0, 0], [960, 1016, 1016, 832, 768, 960, 0, 768, 0, 0], [768, 960, 1008, 1008, 832, 960, 0, 768, 0, 0], [832, 960, 1008, 1008, 768, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_024.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_025.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_026.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_027.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_028.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_029.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_030.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_031.excludes order after

#print axioms typed_original_dispositions_16_000
#print axioms typed_original_dispositions_16_008
#print axioms typed_original_dispositions_16_016
#print axioms typed_original_dispositions_16_024
end FiniteTopology.R865TenTargetReplay
