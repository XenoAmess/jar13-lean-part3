module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors1136
public import FiniteTopologyR865TenOriginalFirstTwoWindow0103
public import FiniteTopologyR865OriginalTenGeometricDonors0240
public import FiniteTopologyR865TenOriginalFirstTwoWindow0005
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors024_036
public import FiniteTopologyR865OriginalTenGeometricDonors0884
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0696
public import FiniteTopologyR865OriginalTenGeometricDonors0380
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0024
public import FiniteTopologyR865OriginalTenGeometricDonors0460
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0120
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0048
public import FiniteTopologyR865OriginalTenGeometricDonors0824
public import FiniteTopologyR865OriginalTenGeometricDonors0292
public import FiniteTopologyR865TenOriginalFirstTwoWindow0054
public import FiniteTopologyR865OriginalTenGeometricDonors0296
public import FiniteTopologyR865TenOriginalFirstTwoWindow0122
public import FiniteTopologyR865TenOriginalFirstTwoWindow0087
public import FiniteTopologyR865TenOriginalFirstTwoWindow0060
public import FiniteTopologyR865TenOriginalFirstTwoWindow0095
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0628
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0796
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0008
public import FiniteTopologyR865OriginalTenGeometricDonors0176
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0088
public import FiniteTopologyR865TenOriginalFirstTwoWindow0004
public import FiniteTopologyR865OriginalTenGeometricDonors0792
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0420

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_24_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock24.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock24.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock24.extract 32 40).toList = [[784, 944, 992, 992, 0, 0, 0, 768, 0, 0], [784, 944, 992, 960, 0, 0, 0, 768, 0, 0], [784, 912, 992, 992, 0, 0, 0, 768, 0, 0], [152, 992, 1016, 0, 0, 896, 896, 0, 0, 0], [152, 1016, 1016, 0, 0, 896, 896, 0, 0, 0], [152, 1016, 1000, 0, 0, 896, 896, 0, 0, 0], [152, 1000, 1008, 0, 0, 896, 896, 0, 0, 0], [176, 896, 1008, 1008, 0, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_032.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0103_excludes (r := [784, 944, 992, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_034.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0005_excludes (r := [152, 992, 1016, 0, 0, 896, 896, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst024_036.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_037.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original024_038.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst024_039.first_cover_on_original order) after

theorem typed_original_dispositions_24_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock24.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock24.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock24.extract 40 48).toList = [[176, 896, 1008, 976, 0, 0, 896, 0, 0, 0], [176, 896, 976, 992, 0, 0, 896, 0, 0, 0], [400, 672, 1008, 1008, 0, 0, 896, 0, 0, 0], [400, 672, 1008, 976, 0, 0, 896, 0, 0, 0], [400, 672, 976, 992, 0, 0, 896, 0, 0, 0], [784, 352, 1008, 1008, 0, 0, 0, 768, 0, 0], [784, 352, 1008, 944, 0, 0, 0, 768, 0, 0], [784, 352, 1008, 912, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_040.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original024_041.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_042.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original024_043.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original024_044.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_045.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_046.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0054_excludes (r := [784, 352, 1008, 912, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_24_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock24.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock24.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock24.extract 48 56).toList = [[784, 352, 1008, 992, 0, 0, 0, 768, 0, 0], [784, 352, 1008, 928, 0, 0, 0, 768, 0, 0], [784, 352, 944, 976, 0, 0, 0, 768, 0, 0], [784, 352, 944, 992, 0, 0, 0, 768, 0, 0], [784, 352, 944, 960, 0, 0, 0, 768, 0, 0], [784, 352, 912, 992, 0, 0, 0, 768, 0, 0], [584, 1008, 1016, 0, 448, 896, 0, 0, 0, 0], [584, 1016, 1016, 0, 448, 896, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_048.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0122_excludes (r := [784, 352, 1008, 928, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0087_excludes (r := [784, 352, 944, 976, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0087_excludes (r := [784, 352, 944, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0060_excludes (r := [784, 352, 944, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0095_excludes (r := [784, 352, 912, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original024_054.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original024_055.excludes order after

theorem typed_original_dispositions_24_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock24.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock24.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock24.extract 56 64).toList = [[176, 784, 1008, 1008, 0, 0, 896, 0, 0, 0], [176, 784, 1008, 976, 0, 0, 896, 0, 0, 0], [176, 784, 1008, 992, 0, 0, 896, 0, 0, 0], [176, 784, 976, 992, 0, 0, 896, 0, 0, 0], [176, 784, 992, 992, 0, 0, 896, 0, 0, 0], [152, 992, 1016, 0, 0, 896, 768, 0, 0, 0], [152, 1016, 1016, 0, 0, 896, 768, 0, 0, 0], [152, 1016, 1000, 0, 0, 896, 768, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_056.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original024_057.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_058.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original024_059.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original024_060.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0004_excludes (r := [152, 992, 1016, 0, 0, 896, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_062.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original024_063.excludes order after

#print axioms typed_original_dispositions_24_032
#print axioms typed_original_dispositions_24_040
#print axioms typed_original_dispositions_24_048
#print axioms typed_original_dispositions_24_056
end FiniteTopology.R865TenTargetReplay
