module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenSplitMixed021_096Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors1608
public import FiniteTopologyR865OriginalTenGeometricDonors1540
public import FiniteTopologyR865OriginalTenGeometricDonors0780
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0724
public import FiniteTopologyR865OriginalTenGeometricDonors1132
public import FiniteTopologyR865OriginalTenGeometricDonors0784
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0480
public import FiniteTopologyR865OriginalTenGeometricDonors0876
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0344
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0368
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0224
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0316
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0436
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0460
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0764
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0488
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0236
public import FiniteTopologyR865OriginalTenImmediateOrdTwo014
public import FiniteTopologyR865OriginalTenGeometricDonors1328
public import FiniteTopologyR865OriginalTenGeometricDonors0452
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0120
public import FiniteTopologyR865TenOriginalFirstTwoWindow0103
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0684
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0668
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0336

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_21_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock21.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock21.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock21.extract 96 104).toList = [[304, 1008, 1008, 1008, 0, 0, 768, 768, 0, 0], [304, 1008, 1008, 976, 0, 0, 768, 768, 0, 0], [304, 1008, 1008, 880, 0, 0, 768, 768, 0, 0], [304, 1008, 1008, 848, 0, 0, 768, 768, 0, 0], [304, 1008, 976, 976, 0, 0, 768, 768, 0, 0], [304, 1008, 976, 992, 0, 0, 768, 768, 0, 0], [304, 1008, 976, 880, 0, 0, 768, 768, 0, 0], [304, 1008, 976, 848, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed021_096.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric021_097.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric021_098.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric021_099.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_100.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric021_101.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric021_102.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_103.excludes order after

theorem typed_original_dispositions_21_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock21.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock21.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock21.extract 104 112).toList = [[304, 1008, 976, 864, 0, 0, 768, 768, 0, 0], [304, 1008, 880, 944, 0, 0, 768, 768, 0, 0], [304, 1008, 880, 912, 0, 0, 768, 768, 0, 0], [304, 1008, 848, 912, 0, 0, 768, 768, 0, 0], [304, 1008, 848, 928, 0, 0, 768, 768, 0, 0], [304, 976, 976, 880, 0, 0, 768, 768, 0, 0], [304, 976, 976, 864, 0, 0, 768, 768, 0, 0], [304, 976, 992, 976, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric021_104.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_105.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_106.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_107.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_108.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_109.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_110.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_111.excludes order after

theorem typed_original_dispositions_21_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock21.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock21.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock21.extract 112 120).toList = [[304, 976, 992, 880, 0, 0, 768, 768, 0, 0], [304, 976, 992, 848, 0, 0, 768, 768, 0, 0], [304, 976, 880, 944, 0, 0, 768, 768, 0, 0], [304, 976, 880, 912, 0, 0, 768, 768, 0, 0], [304, 976, 880, 928, 0, 0, 768, 768, 0, 0], [304, 976, 864, 912, 0, 0, 768, 768, 0, 0], [304, 976, 864, 928, 0, 0, 768, 768, 0, 0], [352, 768, 992, 992, 992, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric021_112.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_113.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_114.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_115.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_116.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo014_excludes (r := [304, 976, 864, 912, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo014_excludes (r := [304, 976, 864, 928, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric021_119.first_cover order) after

theorem typed_original_dispositions_21_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock21.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock21.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock21.extract 120 128).toList = [[352, 768, 992, 992, 928, 0, 0, 768, 0, 0], [352, 768, 992, 928, 928, 0, 0, 768, 0, 0], [352, 768, 992, 928, 960, 0, 0, 768, 0, 0], [352, 768, 928, 960, 928, 0, 0, 768, 0, 0], [392, 1008, 1016, 0, 640, 768, 640, 0, 0, 0], [392, 1016, 1016, 0, 640, 768, 640, 0, 0, 0], [400, 640, 992, 1008, 0, 640, 768, 0, 0, 0], [400, 640, 1008, 1008, 0, 640, 768, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric021_120.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_121.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric021_122.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0103_excludes (r := [352, 768, 928, 960, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_124.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_125.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_126.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_127.excludes order after

#print axioms typed_original_dispositions_21_096
#print axioms typed_original_dispositions_21_104
#print axioms typed_original_dispositions_21_112
#print axioms typed_original_dispositions_21_120
end FiniteTopology.R865TenTargetReplay
