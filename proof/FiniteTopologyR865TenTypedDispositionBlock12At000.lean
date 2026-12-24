module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenImmediateOrdTwo007
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors031_117
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1752
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1712
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1500
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1408
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1256
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1200
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0592
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1740
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1676
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1756
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0932
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1056
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0464
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1748
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0112
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1656
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1628
public import FiniteTopologyR865TenOriginalFirstCoverClosedImage012_023
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1704
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1608

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_12_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock12.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock12.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock12.extract 0 8).toList = [[1008, 984, 1000, 0, 960, 960, 768, 768, 0, 0], [1016, 1016, 1016, 0, 960, 960, 768, 768, 0, 0], [1016, 1016, 984, 0, 960, 960, 768, 768, 0, 0], [1016, 984, 1000, 0, 960, 960, 768, 768, 0, 0], [960, 1008, 1008, 1008, 0, 960, 768, 768, 0, 0], [960, 992, 992, 992, 992, 0, 768, 768, 0, 0], [960, 992, 992, 992, 864, 0, 768, 768, 0, 0], [960, 992, 992, 864, 864, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo007_excludes (r := [1008, 984, 1000, 0, 960, 960, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst012_001.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_002.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo007_excludes (r := [1016, 984, 1000, 0, 960, 960, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_004.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_005.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_006.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_007.excludes order after

theorem typed_original_dispositions_12_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock12.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock12.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock12.extract 8 16).toList = [[960, 992, 992, 864, 928, 0, 768, 768, 0, 0], [1020, 1020, 960, 992, 992, 0, 768, 768, 0, 0], [992, 1016, 1016, 960, 992, 0, 768, 768, 0, 0], [976, 976, 1008, 1008, 0, 960, 768, 768, 0, 0], [960, 1016, 1016, 992, 992, 0, 768, 768, 0, 0], [960, 992, 864, 864, 864, 0, 768, 768, 0, 0], [960, 992, 864, 928, 864, 0, 768, 768, 0, 0], [1020, 1020, 960, 992, 864, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_008.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_009.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_010.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_011.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_012.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_013.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_014.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_015.excludes order after

theorem typed_original_dispositions_12_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock12.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock12.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock12.extract 16 24).toList = [[864, 1016, 1016, 960, 992, 0, 768, 768, 0, 0], [992, 1016, 1016, 960, 864, 0, 768, 768, 0, 0], [976, 848, 1008, 1008, 0, 960, 768, 768, 0, 0], [960, 1016, 1016, 992, 864, 0, 768, 768, 0, 0], [912, 976, 1008, 1008, 768, 960, 0, 768, 0, 0], [1016, 1016, 1000, 960, 992, 0, 768, 768, 0, 0], [976, 1008, 1008, 1008, 0, 960, 768, 768, 0, 0], [904, 1008, 1016, 768, 960, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_016.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_017.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_018.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_019.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_020.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_021.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_022.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_023.excludes order after

theorem typed_original_dispositions_12_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock12.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock12.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock12.extract 24 32).toList = [[904, 1016, 1016, 768, 960, 960, 0, 768, 0, 0], [912, 960, 1008, 1008, 768, 960, 0, 768, 0, 0], [960, 864, 928, 864, 864, 0, 768, 768, 0, 0], [960, 864, 928, 864, 928, 0, 768, 768, 0, 0], [1020, 1020, 960, 864, 928, 0, 768, 768, 0, 0], [928, 1016, 1016, 960, 864, 0, 768, 768, 0, 0], [848, 912, 1008, 1008, 0, 960, 768, 768, 0, 0], [960, 1016, 1016, 864, 928, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_024.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_025.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo007_excludes (r := [960, 864, 928, 864, 864, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo007_excludes (r := [960, 864, 928, 864, 928, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo007_excludes (r := [1020, 1020, 960, 864, 928, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo007_excludes (r := [928, 1016, 1016, 960, 864, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo007_excludes (r := [848, 912, 1008, 1008, 0, 960, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_031.excludes order after

#print axioms typed_original_dispositions_12_000
#print axioms typed_original_dispositions_12_008
#print axioms typed_original_dispositions_12_016
#print axioms typed_original_dispositions_12_024
end FiniteTopology.R865TenTargetReplay
