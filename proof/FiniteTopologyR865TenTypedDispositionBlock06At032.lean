module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0404
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0088
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0092
public import FiniteTopologyR865OriginalTenImmediateOrdTwo005
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0508
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0432
public import FiniteTopologyR865OriginalTenGeometricDonors0516
public import FiniteTopologyR865OriginalTenGeometricDonors0428
public import FiniteTopologyR865OriginalTenGeometricDonors0408
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0196
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0224
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0184
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0100
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0036
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1356
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors025_066
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0868
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors003_065
public import FiniteTopologyR865OriginalTenGeometricDonors1312
public import FiniteTopologyR865TenOriginalFirstTwoWindow0040
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1332
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0828
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0680
public import FiniteTopologyR865OriginalTenGeometricDonors1316
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1188
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors036_042
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0756

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_06_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock06.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock06.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock06.extract 32 40).toList = [[528, 992, 944, 960, 0, 384, 640, 0, 0, 0], [528, 992, 928, 976, 0, 384, 640, 0, 0, 0], [528, 992, 432, 976, 0, 384, 640, 0, 0, 0], [528, 992, 432, 960, 0, 384, 640, 0, 0, 0], [528, 1008, 1008, 976, 0, 384, 640, 0, 0, 0], [528, 1008, 1008, 960, 0, 384, 640, 0, 0, 0], [528, 1008, 944, 976, 0, 384, 640, 0, 0, 0], [528, 1008, 944, 960, 0, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_032.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_033.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_034.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo005_excludes (r := [528, 992, 432, 960, 0, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_036.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_037.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_038.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_039.first_cover order) after

theorem typed_original_dispositions_06_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock06.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock06.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock06.extract 40 48).toList = [[528, 1008, 928, 976, 0, 384, 640, 0, 0, 0], [528, 1008, 928, 960, 0, 384, 640, 0, 0, 0], [528, 1008, 432, 976, 0, 384, 640, 0, 0, 0], [528, 1008, 432, 960, 0, 384, 640, 0, 0, 0], [288, 576, 992, 992, 992, 0, 0, 768, 0, 0], [288, 576, 992, 992, 928, 0, 0, 768, 0, 0], [288, 576, 992, 928, 928, 0, 0, 768, 0, 0], [288, 576, 992, 928, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_040.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_041.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_042.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_043.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_044.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_045.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo005_excludes (r := [288, 576, 992, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo005_excludes (r := [288, 576, 992, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_06_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock06.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock06.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock06.extract 48 56).toList = [[288, 576, 928, 960, 928, 0, 0, 768, 0, 0], [392, 1008, 1016, 0, 896, 896, 896, 0, 0, 0], [392, 1016, 1016, 0, 896, 896, 896, 0, 0, 0], [400, 896, 992, 1008, 0, 896, 896, 0, 0, 0], [400, 896, 1008, 1008, 0, 896, 896, 0, 0, 0], [416, 896, 896, 992, 992, 0, 896, 0, 0, 0], [1020, 1020, 448, 704, 448, 704, 0, 0, 0, 0], [704, 1016, 1016, 448, 704, 448, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo005_excludes (r := [288, 576, 928, 960, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_049.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst006_050.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_051.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst006_052.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_053.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0040_excludes (r := [1020, 1020, 448, 704, 448, 704, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_055.excludes order after

theorem typed_original_dispositions_06_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock06.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock06.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock06.extract 56 64).toList = [[448, 704, 1008, 1008, 448, 704, 0, 0, 0, 0], [400, 400, 992, 992, 0, 896, 896, 0, 0, 0], [400, 400, 992, 1008, 0, 896, 896, 0, 0, 0], [400, 400, 1008, 1008, 0, 896, 896, 0, 0, 0], [416, 896, 416, 992, 992, 0, 896, 0, 0, 0], [392, 1008, 1016, 0, 896, 896, 384, 0, 0, 0], [392, 1016, 1016, 0, 896, 896, 384, 0, 0, 0], [400, 384, 992, 1008, 0, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_056.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_057.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_058.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst006_059.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric006_060.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_061.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst006_062.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original006_063.excludes order after

#print axioms typed_original_dispositions_06_032
#print axioms typed_original_dispositions_06_040
#print axioms typed_original_dispositions_06_048
#print axioms typed_original_dispositions_06_056
end FiniteTopology.R865TenTargetReplay
