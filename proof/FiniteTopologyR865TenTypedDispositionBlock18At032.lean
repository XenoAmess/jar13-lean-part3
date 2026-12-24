module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors017_086
public import FiniteTopologyR865OriginalTenGeometricDonors1012
public import FiniteTopologyR865OriginalTenGeometricDonors1068
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors006_064
public import FiniteTopologyR865OriginalTenGeometricDonors0492
public import FiniteTopologyR865OriginalTenGeometricDonors0448
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors018_038
public import FiniteTopologyR865OriginalTenGeometricDonors0868
public import FiniteTopologyR865OriginalTenGeometricDonors1128
public import FiniteTopologyR865OriginalTenGeometricDonors0268
public import FiniteTopologyR865OriginalTenGeometricDonors0272
public import FiniteTopologyR865OriginalTenGeometricDonors1052
public import FiniteTopologyR865OriginalTenGeometricDonors0020
public import FiniteTopologyR865TenOriginalFirstTwoWindow0051
public import FiniteTopologyR865OriginalTenGeometricDonors0368
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0116
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0040
public import FiniteTopologyR865OriginalTenGeometricDonors0160
public import FiniteTopologyR865OriginalTenGeometricDonors0064

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_18_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock18.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock18.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock18.extract 32 40).toList = [[408, 1016, 1016, 0, 0, 896, 896, 0, 0, 0], [408, 1016, 1000, 0, 0, 896, 896, 0, 0, 0], [408, 1000, 1008, 0, 0, 896, 896, 0, 0, 0], [432, 896, 1008, 1008, 0, 0, 896, 0, 0, 0], [432, 896, 1008, 976, 0, 0, 896, 0, 0, 0], [432, 896, 976, 992, 0, 0, 896, 0, 0, 0], [816, 832, 1008, 1008, 0, 0, 0, 768, 0, 0], [816, 832, 1008, 944, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst018_032.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_033.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_034.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst018_035.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_036.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_037.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst018_038.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_039.first_cover order) after

theorem typed_original_dispositions_18_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock18.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock18.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock18.extract 40 48).toList = [[816, 832, 1008, 976, 0, 0, 0, 768, 0, 0], [816, 832, 1008, 912, 0, 0, 0, 768, 0, 0], [816, 832, 1008, 960, 0, 0, 0, 768, 0, 0], [816, 832, 944, 976, 0, 0, 0, 768, 0, 0], [816, 832, 944, 960, 0, 0, 0, 768, 0, 0], [816, 832, 976, 992, 0, 0, 0, 768, 0, 0], [816, 832, 976, 928, 0, 0, 0, 768, 0, 0], [456, 1008, 1016, 0, 704, 832, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_040.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_041.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_042.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_043.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_044.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_045.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0051_excludes (r := [816, 832, 976, 928, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_047.first_cover order) after

theorem typed_original_dispositions_18_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock18.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock18.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock18.extract 48 56).toList = [[456, 1016, 1016, 0, 704, 832, 0, 0, 0, 0], [432, 656, 1008, 1008, 0, 0, 896, 0, 0, 0], [432, 656, 1008, 976, 0, 0, 896, 0, 0, 0], [432, 656, 1008, 992, 0, 0, 896, 0, 0, 0], [432, 656, 976, 992, 0, 0, 896, 0, 0, 0], [432, 656, 992, 992, 0, 0, 896, 0, 0, 0], [816, 336, 1008, 1008, 0, 0, 0, 768, 0, 0], [816, 336, 1008, 944, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_048.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_049.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_050.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_051.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original018_052.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original018_053.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst018_054.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_055.first_cover order) after

theorem typed_original_dispositions_18_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock18.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock18.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock18.extract 56 64).toList = [[816, 336, 1008, 976, 0, 0, 0, 768, 0, 0], [816, 336, 1008, 912, 0, 0, 0, 768, 0, 0], [816, 336, 1008, 992, 0, 0, 0, 768, 0, 0], [816, 336, 1008, 928, 0, 0, 0, 768, 0, 0], [816, 336, 1008, 960, 0, 0, 0, 768, 0, 0], [816, 336, 944, 976, 0, 0, 0, 768, 0, 0], [816, 336, 944, 992, 0, 0, 0, 768, 0, 0], [816, 336, 944, 960, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_056.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_057.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_058.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_059.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_060.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_061.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_062.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric018_063.first_cover order) after

#print axioms typed_original_dispositions_18_032
#print axioms typed_original_dispositions_18_040
#print axioms typed_original_dispositions_18_048
#print axioms typed_original_dispositions_18_056
end FiniteTopology.R865TenTargetReplay
