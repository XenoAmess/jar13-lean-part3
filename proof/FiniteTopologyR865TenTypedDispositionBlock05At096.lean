module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0692
public import FiniteTopologyR865OriginalTenGeometricDonors0688
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0564
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0228
public import FiniteTopologyR865OriginalTenImmediateOrdTwo003
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0136
public import FiniteTopologyR865OriginalTenGeometricDonors1260
public import FiniteTopologyR865OriginalTenGeometricDonors0428
public import FiniteTopologyR865TenOriginalFirstTwoWindow0125
public import FiniteTopologyR865OriginalTenGeometricDonors0248
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0024
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0756
public import FiniteTopologyR865OriginalTenImmediateOrdTwo004
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0352
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0096
public import FiniteTopologyR865TenOriginalFirstCoverClosedImage005_119
public import FiniteTopologyR865OriginalTenGeometricDonors0128
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0016
public import FiniteTopologyR865TenOriginalFirstTwoWindow0091
public import FiniteTopologyR865TenOriginalFirstTwoWindow0034
public import FiniteTopologyR865TenOriginalFirstTwoWindow0046

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_05_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock05.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock05.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock05.extract 96 104).toList = [[48, 976, 992, 976, 0, 0, 768, 768, 0, 0], [48, 976, 992, 880, 0, 0, 768, 768, 0, 0], [48, 976, 992, 848, 0, 0, 768, 768, 0, 0], [48, 976, 880, 944, 0, 0, 768, 768, 0, 0], [48, 976, 880, 912, 0, 0, 768, 768, 0, 0], [48, 976, 880, 928, 0, 0, 768, 768, 0, 0], [48, 976, 864, 912, 0, 0, 768, 768, 0, 0], [48, 976, 864, 928, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_096.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_097.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_098.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_099.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo003_excludes (r := [48, 976, 880, 912, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_101.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo003_excludes (r := [48, 976, 864, 912, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo003_excludes (r := [48, 976, 864, 928, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_05_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock05.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock05.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock05.extract 104 112).toList = [[96, 768, 992, 992, 992, 0, 0, 768, 0, 0], [96, 768, 992, 992, 928, 0, 0, 768, 0, 0], [96, 768, 992, 928, 928, 0, 0, 768, 0, 0], [96, 768, 992, 928, 960, 0, 0, 768, 0, 0], [96, 768, 928, 960, 928, 0, 0, 768, 0, 0], [520, 1008, 1016, 0, 384, 640, 384, 0, 0, 0], [520, 1016, 1016, 0, 384, 640, 384, 0, 0, 0], [528, 384, 992, 1008, 0, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_104.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_105.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0125_excludes (r := [96, 768, 992, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_107.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_108.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo003_excludes (r := [520, 1008, 1016, 0, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_110.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo003_excludes (r := [528, 384, 992, 1008, 0, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_05_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock05.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock05.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock05.extract 112 120).toList = [[528, 384, 1008, 1008, 0, 384, 640, 0, 0, 0], [48, 272, 960, 1008, 0, 0, 768, 768, 0, 0], [48, 272, 960, 992, 0, 0, 768, 768, 0, 0], [48, 272, 1008, 1008, 0, 0, 768, 768, 0, 0], [48, 272, 1008, 976, 0, 0, 768, 768, 0, 0], [48, 272, 1008, 992, 0, 0, 768, 768, 0, 0], [48, 272, 976, 992, 0, 0, 768, 768, 0, 0], [48, 272, 992, 992, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_112.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo003_excludes (r := [48, 272, 960, 1008, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo004_excludes (r := [48, 272, 960, 992, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_115.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_116.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_117.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo004_excludes (r := [48, 272, 976, 992, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_119.excludes order after

theorem typed_original_dispositions_05_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock05.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock05.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock05.extract 120 128).toList = [[96, 288, 768, 992, 992, 0, 0, 768, 0, 0], [96, 288, 768, 992, 928, 0, 0, 768, 0, 0], [96, 288, 768, 992, 960, 0, 0, 768, 0, 0], [96, 288, 768, 928, 960, 0, 0, 768, 0, 0], [96, 288, 768, 960, 960, 0, 0, 768, 0, 0], [288, 576, 288, 992, 992, 0, 0, 768, 0, 0], [288, 576, 288, 992, 928, 0, 0, 768, 0, 0], [288, 576, 288, 992, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_120.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_121.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0091_excludes (r := [96, 288, 768, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo004_excludes (r := [96, 288, 768, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0034_excludes (r := [96, 288, 768, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0046_excludes (r := [288, 576, 288, 992, 992, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo004_excludes (r := [288, 576, 288, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo004_excludes (r := [288, 576, 288, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_05_096
#print axioms typed_original_dispositions_05_104
#print axioms typed_original_dispositions_05_112
#print axioms typed_original_dispositions_05_120
end FiniteTopology.R865TenTargetReplay
