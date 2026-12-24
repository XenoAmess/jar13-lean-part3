module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0312
public import FiniteTopologyR865OriginalTenGeometricDonors0700
public import FiniteTopologyR865OriginalTenGeometricDonors1324
public import FiniteTopologyR865OriginalTenGeometricDonors0440
public import FiniteTopologyR865OriginalTenGeometricDonors0492
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0172
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0116
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0048
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0128
public import FiniteTopologyR865OriginalTenImmediateOrdTwo008
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0924
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0456
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0212
public import FiniteTopologyR865OriginalTenGeometricDonors0616
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0248
public import FiniteTopologyR865OriginalTenGeometricDonors0528
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0348
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0276
public import FiniteTopologyR865OriginalTenGeometricDonors0940
public import FiniteTopologyR865TenOriginalFirstTwoWindow0050
public import FiniteTopologyR865TenOriginalFirstTwoWindow0093
public import FiniteTopologyR865TenOriginalFirstTwoWindow0059
public import FiniteTopologyR865OriginalTenImmediateOrdTwo009
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0560

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_14_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock14.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock14.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock14.extract 96 104).toList = [[400, 1008, 928, 960, 0, 384, 640, 0, 0, 0], [400, 1008, 928, 720, 0, 384, 640, 0, 0, 0], [800, 320, 992, 992, 992, 0, 0, 768, 0, 0], [800, 320, 992, 992, 928, 0, 0, 768, 0, 0], [800, 320, 992, 992, 960, 0, 0, 768, 0, 0], [800, 320, 992, 928, 928, 0, 0, 768, 0, 0], [800, 320, 992, 928, 960, 0, 0, 768, 0, 0], [800, 320, 992, 960, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_096.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_097.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_098.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_099.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_100.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_101.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_102.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_103.excludes order after

theorem typed_original_dispositions_14_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock14.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock14.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock14.extract 104 112).toList = [[800, 320, 928, 928, 960, 0, 0, 768, 0, 0], [800, 320, 928, 960, 960, 0, 0, 768, 0, 0], [520, 1008, 1016, 0, 896, 384, 384, 0, 0, 0], [520, 1016, 1016, 0, 896, 384, 384, 0, 0, 0], [528, 384, 992, 1008, 0, 896, 384, 0, 0, 0], [528, 384, 1008, 1008, 0, 896, 384, 0, 0, 0], [384, 544, 384, 992, 992, 0, 896, 0, 0, 0], [784, 48, 960, 1008, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_104.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_105.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo008_excludes (r := [520, 1008, 1016, 0, 896, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_107.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo008_excludes (r := [528, 384, 992, 1008, 0, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_109.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_110.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_111.excludes order after

theorem typed_original_dispositions_14_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock14.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock14.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock14.extract 112 120).toList = [[784, 48, 960, 992, 0, 0, 768, 768, 0, 0], [784, 48, 1008, 1008, 0, 0, 768, 768, 0, 0], [784, 48, 1008, 976, 0, 0, 768, 768, 0, 0], [784, 48, 1008, 992, 0, 0, 768, 768, 0, 0], [784, 48, 976, 992, 0, 0, 768, 768, 0, 0], [784, 48, 992, 992, 0, 0, 768, 768, 0, 0], [800, 96, 768, 992, 992, 0, 0, 768, 0, 0], [800, 96, 768, 992, 928, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo008_excludes (r := [784, 48, 960, 992, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_113.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_114.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_115.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_116.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_117.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_118.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0050_excludes (r := [800, 96, 768, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_14_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock14.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock14.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock14.extract 120 128).toList = [[800, 96, 768, 992, 960, 0, 0, 768, 0, 0], [800, 96, 768, 928, 960, 0, 0, 768, 0, 0], [800, 96, 768, 960, 960, 0, 0, 768, 0, 0], [1020, 1020, 448, 192, 768, 768, 0, 0, 0, 0], [768, 1016, 1016, 448, 192, 768, 0, 0, 0, 0], [528, 528, 992, 992, 0, 896, 384, 0, 0, 0], [528, 528, 992, 1008, 0, 896, 384, 0, 0, 0], [528, 528, 1008, 1008, 0, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric014_120.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0093_excludes (r := [800, 96, 768, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0059_excludes (r := [800, 96, 768, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo008_excludes (r := [1020, 1020, 448, 192, 768, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo009_excludes (r := [768, 1016, 1016, 448, 192, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo009_excludes (r := [528, 528, 992, 992, 0, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo009_excludes (r := [528, 528, 992, 1008, 0, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original014_127.excludes order after

#print axioms typed_original_dispositions_14_096
#print axioms typed_original_dispositions_14_104
#print axioms typed_original_dispositions_14_112
#print axioms typed_original_dispositions_14_120
end FiniteTopology.R865TenTargetReplay
