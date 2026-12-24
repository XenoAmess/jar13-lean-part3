module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0564
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0588
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0520
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0648
public import FiniteTopologyR865OriginalTenGeometricDonors1600
public import FiniteTopologyR865OriginalTenImmediateOrdTwo027
public import FiniteTopologyR865OriginalTenImmediateOrdTwo028
public import FiniteTopologyR865OriginalTenGeometricDonors1516
public import FiniteTopologyR865OriginalTenGeometricDonors1416
public import FiniteTopologyR865OriginalTenGeometricDonors1648
public import FiniteTopologyR865OriginalTenGeometricDonors0928
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0736
public import FiniteTopologyR865OriginalTenGeometricDonors0912
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0808
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0692
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0812
public import FiniteTopologyR865OriginalTenGeometricDonors1748
public import FiniteTopologyR865OriginalTenGeometricDonors1712
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1180
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0964
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0984
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0916
public import FiniteTopologyR865OriginalTenGeometricDonors0916
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0672
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0772
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0464
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0592
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0640

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_38_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock38.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock38.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock38.extract 0 8).toList = [[1008, 880, 944, 848, 0, 0, 768, 768, 0, 0], [1008, 880, 912, 848, 0, 0, 768, 768, 0, 0], [1008, 880, 912, 864, 0, 0, 768, 768, 0, 0], [1008, 880, 912, 912, 0, 0, 768, 768, 0, 0], [1008, 880, 912, 928, 0, 0, 768, 768, 0, 0], [1000, 1016, 1016, 768, 992, 0, 0, 768, 0, 0], [1008, 848, 864, 912, 0, 0, 768, 768, 0, 0], [1008, 848, 928, 848, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_000.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_001.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_002.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_003.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_004.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_005.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo027_excludes (r := [1008, 848, 864, 912, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo028_excludes (r := [1008, 848, 928, 848, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_38_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock38.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock38.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock38.extract 8 16).toList = [[984, 1008, 1016, 0, 768, 960, 0, 768, 0, 0], [984, 1008, 1000, 0, 768, 960, 0, 768, 0, 0], [984, 1016, 1016, 0, 768, 960, 0, 768, 0, 0], [984, 1016, 1000, 0, 768, 960, 0, 768, 0, 0], [976, 976, 880, 880, 0, 0, 768, 768, 0, 0], [976, 976, 880, 864, 0, 0, 768, 768, 0, 0], [976, 976, 880, 944, 0, 0, 768, 768, 0, 0], [976, 976, 880, 928, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_008.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_009.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_010.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_011.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_012.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_013.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_014.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_015.excludes order after

theorem typed_original_dispositions_38_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock38.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock38.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock38.extract 16 24).toList = [[976, 976, 864, 864, 0, 0, 768, 768, 0, 0], [976, 976, 864, 928, 0, 0, 768, 768, 0, 0], [1020, 1020, 0, 992, 992, 0, 768, 768, 0, 0], [992, 1016, 1016, 0, 992, 0, 768, 768, 0, 0], [976, 992, 976, 992, 0, 0, 768, 768, 0, 0], [976, 992, 976, 880, 0, 0, 768, 768, 0, 0], [976, 992, 976, 864, 0, 0, 768, 768, 0, 0], [976, 992, 880, 880, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_016.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_017.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_018.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_019.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_020.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_021.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_022.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_023.first_cover order) after

theorem typed_original_dispositions_38_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock38.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock38.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock38.extract 24 32).toList = [[976, 992, 880, 848, 0, 0, 768, 768, 0, 0], [976, 992, 880, 944, 0, 0, 768, 768, 0, 0], [976, 992, 880, 912, 0, 0, 768, 768, 0, 0], [976, 992, 848, 864, 0, 0, 768, 768, 0, 0], [976, 992, 848, 928, 0, 0, 768, 768, 0, 0], [976, 880, 880, 912, 0, 0, 768, 768, 0, 0], [976, 880, 880, 928, 0, 0, 768, 768, 0, 0], [976, 880, 944, 880, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_024.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_025.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_026.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_027.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_028.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_029.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_030.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_031.excludes order after

#print axioms typed_original_dispositions_38_000
#print axioms typed_original_dispositions_38_008
#print axioms typed_original_dispositions_38_016
#print axioms typed_original_dispositions_38_024
end FiniteTopology.R865TenTargetReplay
