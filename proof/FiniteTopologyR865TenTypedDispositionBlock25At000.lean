module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstTwoWindow0096
public import FiniteTopologyR865TenOriginalFirstTwoWindow0035
public import FiniteTopologyR865TenOriginalFirstTwoWindow0061
public import FiniteTopologyR865OriginalTenImmediateOrdTwo016
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0084
public import FiniteTopologyR865OriginalTenGeometricDonors0640
public import FiniteTopologyR865TenOriginalFirstTwoWindow0001
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0164
public import FiniteTopologyR865TenOriginalFirstTwoWindow0000
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors024_036
public import FiniteTopologyR865OriginalTenGeometricDonors0888
public import FiniteTopologyR865TenOriginalFirstTwoWindow0070
public import FiniteTopologyR865OriginalTenGeometricDonors0712
public import FiniteTopologyR865OriginalTenGeometricDonors1020
public import FiniteTopologyR865OriginalTenGeometricDonors0244
public import FiniteTopologyR865OriginalTenGeometricDonors1160
public import FiniteTopologyR865OriginalTenGeometricDonors0540
public import FiniteTopologyR865TenSplitMixed025_022Terminal
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors017_086
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors025_025
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors025_026
public import FiniteTopologyR865OriginalTenGeometricDonors0832
public import FiniteTopologyR865OriginalTenGeometricDonors1136
public import FiniteTopologyR865OriginalTenGeometricDonors1072

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_25_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock25.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock25.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock25.extract 0 8).toList = [[304, 576, 944, 976, 0, 0, 0, 768, 0, 0], [304, 576, 944, 960, 0, 0, 0, 768, 0, 0], [304, 576, 976, 992, 0, 0, 0, 768, 0, 0], [304, 576, 976, 928, 0, 0, 0, 768, 0, 0], [56, 960, 1016, 0, 0, 0, 768, 768, 0, 0], [56, 1016, 1016, 0, 0, 0, 768, 768, 0, 0], [56, 1016, 984, 0, 0, 0, 768, 768, 0, 0], [56, 1016, 968, 0, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0096_excludes (r := [304, 576, 944, 976, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0035_excludes (r := [304, 576, 944, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0061_excludes (r := [304, 576, 976, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo016_excludes (r := [304, 576, 976, 928, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original025_004.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_005.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_006.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0001_excludes (r := [56, 1016, 968, 0, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_25_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock25.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock25.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock25.extract 8 16).toList = [[56, 984, 1000, 0, 0, 0, 768, 768, 0, 0], [56, 984, 992, 0, 0, 0, 768, 768, 0, 0], [112, 768, 1008, 1008, 0, 0, 0, 768, 0, 0], [112, 768, 1008, 944, 0, 0, 0, 768, 0, 0], [112, 768, 1008, 912, 0, 0, 0, 768, 0, 0], [112, 768, 944, 976, 0, 0, 0, 768, 0, 0], [112, 768, 944, 960, 0, 0, 0, 768, 0, 0], [1016, 1000, 1008, 224, 768, 0, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original025_008.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0000_excludes (r := [56, 984, 992, 0, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst025_010.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_011.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0061_excludes (r := [112, 768, 1008, 912, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0096_excludes (r := [112, 768, 944, 976, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0070_excludes (r := [112, 768, 944, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_015.first_cover order) after

theorem typed_original_dispositions_25_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock25.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock25.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock25.extract 16 24).toList = [[1020, 1020, 0, 0, 0, 768, 768, 768, 0, 0], [768, 1016, 1016, 0, 0, 0, 768, 768, 0, 0], [768, 768, 1008, 1008, 0, 0, 0, 768, 0, 0], [960, 1016, 1016, 0, 0, 0, 768, 768, 0, 0], [960, 1016, 888, 0, 0, 0, 768, 768, 0, 0], [960, 888, 952, 0, 0, 0, 768, 768, 0, 0], [1016, 1016, 1016, 0, 0, 0, 768, 768, 0, 0], [1016, 1016, 984, 0, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_016.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_017.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_018.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_019.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_020.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_021.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed025_022.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst025_023.first_cover_on_original order) after

theorem typed_original_dispositions_25_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock25.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock25.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock25.extract 24 32).toList = [[1016, 1016, 968, 0, 0, 0, 768, 768, 0, 0], [1016, 1016, 888, 0, 0, 0, 768, 768, 0, 0], [1016, 1016, 856, 0, 0, 0, 768, 768, 0, 0], [1016, 1016, 840, 0, 0, 0, 768, 768, 0, 0], [1016, 984, 1000, 0, 0, 0, 768, 768, 0, 0], [1016, 984, 992, 0, 0, 0, 768, 768, 0, 0], [1016, 984, 888, 0, 0, 0, 768, 768, 0, 0], [1016, 984, 872, 0, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst025_024.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst025_025.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst025_026.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_027.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_028.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_029.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst025_030.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_031.first_cover order) after

#print axioms typed_original_dispositions_25_000
#print axioms typed_original_dispositions_25_008
#print axioms typed_original_dispositions_25_016
#print axioms typed_original_dispositions_25_024
end FiniteTopology.R865TenTargetReplay
