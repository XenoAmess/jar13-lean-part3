module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstTwoWindow0086
public import FiniteTopologyR865TenOriginalFirstTwoWindow0076
public import FiniteTopologyR865OriginalTenGeometricDonors0072
public import FiniteTopologyR865TenOriginalFirstTwoWindow0052
public import FiniteTopologyR865TenOriginalFirstTwoWindow0124
public import FiniteTopologyR865TenOriginalFirstTwoWindow0068
public import FiniteTopologyR865OriginalTenGeometricDonors0872
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors010_120
public import FiniteTopologyR865OriginalTenGeometricDonors0628
public import FiniteTopologyR865OriginalTenGeometricDonors0676
public import FiniteTopologyR865OriginalTenGeometricDonors0580
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors018_081
public import FiniteTopologyR865OriginalTenGeometricDonors0276
public import FiniteTopologyR865OriginalTenGeometricDonors0168
public import FiniteTopologyR865OriginalTenGeometricDonors0280
public import FiniteTopologyR865OriginalTenGeometricDonors0372
public import FiniteTopologyR865OriginalTenGeometricDonors0532
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors011_020
public import FiniteTopologyR865OriginalTenGeometricDonors0324
public import FiniteTopologyR865OriginalTenGeometricDonors0108
public import FiniteTopologyR865OriginalTenGeometricDonors0020
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0020
public import FiniteTopologyR865OriginalTenGeometricDonors1056
public import FiniteTopologyR865OriginalTenGeometricDonors0328
public import FiniteTopologyR865OriginalTenGeometricDonors0232
public import FiniteTopologyR865OriginalTenGeometricDonors0024

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_19_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock19.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock19.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock19.extract 0 8).toList = [[368, 560, 944, 960, 0, 0, 0, 768, 0, 0], [368, 560, 976, 976, 0, 0, 0, 768, 0, 0], [368, 560, 976, 912, 0, 0, 0, 768, 0, 0], [368, 560, 976, 992, 0, 0, 0, 768, 0, 0], [368, 560, 976, 928, 0, 0, 0, 768, 0, 0], [368, 560, 976, 960, 0, 0, 0, 768, 0, 0], [368, 560, 912, 960, 0, 0, 0, 768, 0, 0], [368, 560, 960, 960, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0086_excludes (r := [368, 560, 944, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0076_excludes (r := [368, 560, 976, 976, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0086_excludes (r := [368, 560, 976, 912, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_003.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0052_excludes (r := [368, 560, 976, 928, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0052_excludes (r := [368, 560, 976, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0124_excludes (r := [368, 560, 912, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0068_excludes (r := [368, 560, 960, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_19_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock19.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock19.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock19.extract 8 16).toList = [[1016, 1000, 1008, 480, 608, 0, 0, 0, 0, 0], [792, 1016, 1016, 0, 0, 0, 768, 768, 0, 0], [792, 1016, 1000, 0, 0, 0, 768, 768, 0, 0], [792, 1016, 992, 0, 0, 0, 768, 768, 0, 0], [792, 1000, 1008, 0, 0, 0, 768, 768, 0, 0], [816, 768, 1008, 1008, 0, 0, 0, 768, 0, 0], [816, 768, 1008, 976, 0, 0, 0, 768, 0, 0], [816, 768, 1008, 960, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_008.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst019_009.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_010.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_011.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_012.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst019_013.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_014.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_015.first_cover order) after

theorem typed_original_dispositions_19_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock19.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock19.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock19.extract 16 24).toList = [[816, 768, 976, 992, 0, 0, 0, 768, 0, 0], [904, 1016, 1016, 0, 0, 384, 640, 0, 0, 0], [904, 1016, 1008, 0, 0, 384, 640, 0, 0, 0], [816, 272, 1008, 1008, 0, 0, 0, 768, 0, 0], [816, 272, 1008, 976, 0, 0, 0, 768, 0, 0], [816, 272, 1008, 992, 0, 0, 0, 768, 0, 0], [816, 272, 1008, 960, 0, 0, 0, 768, 0, 0], [816, 272, 976, 992, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_016.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_017.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_018.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst019_019.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_020.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_021.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_022.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_023.first_cover order) after

theorem typed_original_dispositions_19_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock19.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock19.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock19.extract 24 32).toList = [[816, 272, 992, 992, 0, 0, 0, 768, 0, 0], [816, 272, 992, 960, 0, 0, 0, 768, 0, 0], [816, 320, 1008, 1008, 0, 0, 0, 768, 0, 0], [816, 320, 1008, 944, 0, 0, 0, 768, 0, 0], [816, 320, 1008, 976, 0, 0, 0, 768, 0, 0], [816, 320, 1008, 912, 0, 0, 0, 768, 0, 0], [816, 320, 1008, 960, 0, 0, 0, 768, 0, 0], [816, 320, 944, 976, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_024.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original019_025.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst019_026.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_027.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_028.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_029.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_030.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_031.first_cover order) after

#print axioms typed_original_dispositions_19_000
#print axioms typed_original_dispositions_19_008
#print axioms typed_original_dispositions_19_016
#print axioms typed_original_dispositions_19_024
end FiniteTopology.R865TenTargetReplay
