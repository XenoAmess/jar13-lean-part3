module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors0004
public import FiniteTopologyR865OriginalTenGeometricDonors0872
public import FiniteTopologyR865TenOriginalFirstTwoWindow0094
public import FiniteTopologyR865TenOriginalFirstTwoWindow0016
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0744
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0092
public import FiniteTopologyR865OriginalTenGeometricDonors0580
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors019_039
public import FiniteTopologyR865OriginalTenGeometricDonors0076
public import FiniteTopologyR865OriginalTenGeometricDonors0024
public import FiniteTopologyR865TenOriginalFirstTwoWindow0070
public import FiniteTopologyR865OriginalTenGeometricDonors0108
public import FiniteTopologyR865OriginalTenGeometricDonors0280
public import FiniteTopologyR865OriginalTenGeometricDonors0112
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors019_050
public import FiniteTopologyR865OriginalTenGeometricDonors0008
public import FiniteTopologyR865OriginalTenGeometricDonors0236
public import FiniteTopologyR865OriginalTenGeometricDonors0000
public import FiniteTopologyR865TenOriginalFirstTwoWindow0063
public import FiniteTopologyR865TenOriginalFirstTwoWindow0030
public import FiniteTopologyR865OriginalTenGeometricDonors0700
public import FiniteTopologyR865TenOriginalFirstTwoWindow0068
public import FiniteTopologyR865TenOriginalFirstTwoWindow0105
public import FiniteTopologyR865TenOldFirstTwo019_062
public import FiniteTopologyR865OriginalTenGeometricDonors1184

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_19_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock19.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock19.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock19.extract 32 40).toList = [[816, 320, 944, 960, 0, 0, 0, 768, 0, 0], [816, 320, 976, 992, 0, 0, 0, 768, 0, 0], [816, 320, 976, 928, 0, 0, 0, 768, 0, 0], [1020, 1020, 0, 960, 192, 768, 0, 0, 0, 0], [768, 1016, 1016, 0, 960, 192, 0, 0, 0, 0], [192, 768, 1008, 1008, 0, 960, 0, 0, 0, 0], [960, 1016, 1016, 0, 192, 768, 0, 0, 0, 0], [816, 48, 1008, 1008, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_032.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_033.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0094_excludes (r := [816, 320, 976, 928, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0016_excludes (r := [1020, 1020, 0, 960, 192, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original019_036.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original019_037.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_038.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst019_039.first_cover_on_original order) after

theorem typed_original_dispositions_19_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock19.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock19.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock19.extract 40 48).toList = [[816, 48, 1008, 976, 0, 0, 0, 768, 0, 0], [816, 48, 1008, 960, 0, 0, 0, 768, 0, 0], [816, 48, 976, 976, 0, 0, 0, 768, 0, 0], [816, 48, 976, 992, 0, 0, 0, 768, 0, 0], [816, 48, 976, 960, 0, 0, 0, 768, 0, 0], [816, 48, 960, 960, 0, 0, 0, 768, 0, 0], [816, 80, 1008, 1008, 0, 0, 0, 768, 0, 0], [816, 80, 1008, 944, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_040.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_041.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_042.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_043.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0094_excludes (r := [816, 48, 976, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0070_excludes (r := [816, 48, 960, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst019_046.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_047.first_cover order) after

theorem typed_original_dispositions_19_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock19.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock19.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock19.extract 48 56).toList = [[816, 80, 1008, 976, 0, 0, 0, 768, 0, 0], [816, 80, 1008, 912, 0, 0, 0, 768, 0, 0], [816, 80, 1008, 992, 0, 0, 0, 768, 0, 0], [816, 80, 1008, 928, 0, 0, 0, 768, 0, 0], [816, 80, 1008, 960, 0, 0, 0, 768, 0, 0], [816, 80, 944, 976, 0, 0, 0, 768, 0, 0], [816, 80, 944, 992, 0, 0, 0, 768, 0, 0], [816, 80, 944, 960, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_048.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_049.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst019_050.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_051.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_052.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_053.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_054.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_055.first_cover order) after

theorem typed_original_dispositions_19_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock19.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock19.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock19.extract 56 64).toList = [[816, 80, 976, 992, 0, 0, 0, 768, 0, 0], [816, 80, 976, 928, 0, 0, 0, 768, 0, 0], [816, 80, 912, 992, 0, 0, 0, 768, 0, 0], [816, 80, 992, 992, 0, 0, 0, 768, 0, 0], [816, 80, 992, 928, 0, 0, 0, 768, 0, 0], [816, 80, 992, 960, 0, 0, 0, 768, 0, 0], [816, 80, 928, 960, 0, 0, 0, 768, 0, 0], [1008, 1016, 1000, 0, 960, 192, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_056.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0063_excludes (r := [816, 80, 976, 928, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0030_excludes (r := [816, 80, 912, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_059.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0068_excludes (r := [816, 80, 992, 928, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0105_excludes (r := [816, 80, 992, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.oldFirstTwo_019_062_excludes order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_063.first_cover order) after

#print axioms typed_original_dispositions_19_032
#print axioms typed_original_dispositions_19_040
#print axioms typed_original_dispositions_19_048
#print axioms typed_original_dispositions_19_056
end FiniteTopology.R865TenTargetReplay
