module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors0196
public import FiniteTopologyR865TenOriginalFirstTwoWindow0127
public import FiniteTopologyR865TenOriginalFirstTwoWindow0039
public import FiniteTopologyR865TenOriginalFirstTwoWindow0078
public import FiniteTopologyR865TenOriginalFirstTwoWindow0034
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1360
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0968
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1172
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0728
public import FiniteTopologyR865OriginalTenGeometricDonors1200
public import FiniteTopologyR865OriginalTenGeometricDonors0832
public import FiniteTopologyR865OriginalTenGeometricDonors0300
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0280
public import FiniteTopologyR865OriginalTenGeometricDonors0648
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0268
public import FiniteTopologyR865TenSplitMixed029_111Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors1464
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0400
public import FiniteTopologyR865OriginalTenGeometricDonors0972
public import FiniteTopologyR865OriginalTenGeometricDonors0200
public import FiniteTopologyR865TenOriginalFirstTwoWindow0117
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1316
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1296
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0980
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1112
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0800
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0732
public import FiniteTopologyR865OriginalTenGeometricDonors1644

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_29_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock29.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock29.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock29.extract 96 104).toList = [[864, 800, 320, 992, 960, 0, 0, 768, 0, 0], [864, 800, 320, 928, 928, 0, 0, 768, 0, 0], [864, 800, 320, 928, 960, 0, 0, 768, 0, 0], [864, 800, 320, 960, 960, 0, 0, 768, 0, 0], [1020, 1020, 960, 448, 576, 576, 0, 0, 0, 0], [576, 1016, 1016, 960, 448, 576, 0, 0, 0, 0], [576, 576, 1008, 1008, 960, 448, 0, 0, 0, 0], [448, 1016, 1016, 960, 576, 576, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_096.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0127_excludes (r := [864, 800, 320, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0039_excludes (r := [864, 800, 320, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0078_excludes (r := [864, 800, 320, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0034_excludes (r := [1020, 1020, 960, 448, 576, 576, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_101.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_102.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_103.excludes order after

theorem typed_original_dispositions_29_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock29.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock29.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock29.extract 104 112).toList = [[448, 576, 1008, 1008, 960, 576, 0, 0, 0, 0], [960, 1016, 1016, 448, 576, 576, 0, 0, 0, 0], [960, 576, 1008, 1008, 448, 576, 0, 0, 0, 0], [928, 160, 160, 992, 992, 0, 896, 0, 0, 0], [816, 304, 960, 960, 0, 0, 768, 768, 0, 0], [816, 304, 960, 1008, 0, 0, 768, 768, 0, 0], [816, 304, 960, 976, 0, 0, 768, 768, 0, 0], [816, 304, 1008, 1008, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_104.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_105.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_106.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_107.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_108.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_109.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_110.excludes order after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed029_111.verified_original_disposition

theorem typed_original_dispositions_29_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock29.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock29.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock29.extract 112 120).toList = [[816, 304, 1008, 976, 0, 0, 768, 768, 0, 0], [816, 304, 976, 976, 0, 0, 768, 768, 0, 0], [816, 304, 976, 992, 0, 0, 768, 768, 0, 0], [864, 352, 768, 992, 992, 0, 0, 768, 0, 0], [864, 352, 768, 992, 928, 0, 0, 768, 0, 0], [864, 352, 768, 928, 928, 0, 0, 768, 0, 0], [864, 352, 768, 928, 960, 0, 0, 768, 0, 0], [1020, 1020, 960, 448, 576, 384, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_112.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_113.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_114.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_115.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_116.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0117_excludes (r := [864, 352, 768, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_118.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0034_excludes (r := [1020, 1020, 960, 448, 576, 384, 0, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_29_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock29.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock29.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock29.extract 120 128).toList = [[384, 1016, 1016, 960, 448, 576, 0, 0, 0, 0], [576, 1016, 1016, 960, 448, 384, 0, 0, 0, 0], [576, 384, 1008, 1008, 960, 448, 0, 0, 0, 0], [448, 1016, 1016, 960, 576, 384, 0, 0, 0, 0], [448, 384, 1008, 1008, 960, 576, 0, 0, 0, 0], [448, 576, 1008, 1008, 960, 384, 0, 0, 0, 0], [960, 1016, 1016, 448, 576, 384, 0, 0, 0, 0], [960, 384, 1008, 1008, 448, 576, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_120.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_121.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_122.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_123.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_124.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_125.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_126.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_127.first_cover order) after

#print axioms typed_original_dispositions_29_096
#print axioms typed_original_dispositions_29_104
#print axioms typed_original_dispositions_29_112
#print axioms typed_original_dispositions_29_120
end FiniteTopology.R865TenTargetReplay
