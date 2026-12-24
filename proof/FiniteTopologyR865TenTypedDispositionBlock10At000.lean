module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors031_079
public import FiniteTopologyR865OriginalTenGeometricDonors0996
public import FiniteTopologyR865OriginalTenGeometricDonors0604
public import FiniteTopologyR865TenSplitMixed010_004Terminal
public import FiniteTopologyR865TenSplitMixed010_005Terminal
public import FiniteTopologyR865TenSplitMixed010_006Terminal
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors009_100
public import FiniteTopologyR865OriginalTenGeometricDonors0936
public import FiniteTopologyR865OriginalTenGeometricDonors1108
public import FiniteTopologyR865OriginalTenGeometricDonors0136
public import FiniteTopologyR865OriginalTenGeometricDonors0040
public import FiniteTopologyR865OriginalTenGeometricDonors1580
public import FiniteTopologyR865OriginalTenGeometricDonors1416
public import FiniteTopologyR865OriginalTenGeometricDonors0432
public import FiniteTopologyR865TenSplitMixed010_023Terminal
public import FiniteTopologyR865TenSplitMixed010_024Terminal
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors010_025
public import FiniteTopologyR865OriginalTenGeometricDonors0940
public import FiniteTopologyR865OriginalTenGeometricDonors0140
public import FiniteTopologyR865OriginalTenGeometricDonors0096

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_10_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock10.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock10.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock10.extract 0 8).toList = [[944, 432, 976, 992, 0, 0, 896, 0, 0, 0], [968, 1008, 1016, 0, 960, 192, 0, 0, 0, 0], [968, 1016, 1016, 0, 960, 192, 0, 0, 0, 0], [976, 192, 1008, 1008, 0, 960, 0, 0, 0, 0], [880, 816, 1008, 1008, 0, 0, 0, 768, 0, 0], [880, 816, 1008, 944, 0, 0, 0, 768, 0, 0], [880, 816, 1008, 976, 0, 0, 0, 768, 0, 0], [880, 816, 1008, 912, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_000.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_001.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_002.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_003.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed010_004.verified_original_disposition
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed010_005.verified_original_disposition
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed010_006.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_007.first_cover_on_original order) after

theorem typed_original_dispositions_10_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock10.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock10.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock10.extract 8 16).toList = [[880, 816, 1008, 960, 0, 0, 0, 768, 0, 0], [880, 816, 944, 976, 0, 0, 0, 768, 0, 0], [880, 816, 944, 960, 0, 0, 0, 768, 0, 0], [880, 816, 976, 976, 0, 0, 0, 768, 0, 0], [880, 816, 976, 912, 0, 0, 0, 768, 0, 0], [880, 816, 976, 992, 0, 0, 0, 768, 0, 0], [880, 816, 976, 928, 0, 0, 0, 768, 0, 0], [880, 816, 976, 960, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_008.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_009.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_010.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_011.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_012.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_013.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_014.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_015.first_cover order) after

theorem typed_original_dispositions_10_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock10.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock10.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock10.extract 16 24).toList = [[880, 816, 912, 960, 0, 0, 0, 768, 0, 0], [880, 816, 960, 960, 0, 0, 0, 768, 0, 0], [1020, 1020, 992, 480, 544, 0, 0, 0, 0, 0], [544, 1016, 1016, 992, 480, 0, 0, 0, 0, 0], [480, 1016, 1016, 992, 544, 0, 0, 0, 0, 0], [992, 1016, 1016, 480, 544, 0, 0, 0, 0, 0], [976, 80, 1008, 1008, 0, 960, 0, 0, 0, 0], [880, 368, 1008, 1008, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_016.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_017.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_018.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_019.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_020.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_021.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_022.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed010_023.verified_original_disposition

theorem typed_original_dispositions_10_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock10.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock10.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock10.extract 24 32).toList = [[880, 368, 1008, 944, 0, 0, 0, 768, 0, 0], [880, 368, 1008, 912, 0, 0, 0, 768, 0, 0], [880, 368, 944, 944, 0, 0, 0, 768, 0, 0], [880, 368, 944, 976, 0, 0, 0, 768, 0, 0], [880, 368, 944, 912, 0, 0, 0, 768, 0, 0], [880, 368, 944, 960, 0, 0, 0, 768, 0, 0], [880, 368, 912, 912, 0, 0, 0, 768, 0, 0], [880, 368, 912, 928, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed010_024.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_025.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_026.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_027.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_028.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_029.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_030.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_031.first_cover order) after

#print axioms typed_original_dispositions_10_000
#print axioms typed_original_dispositions_10_008
#print axioms typed_original_dispositions_10_016
#print axioms typed_original_dispositions_10_024
end FiniteTopology.R865TenTargetReplay
