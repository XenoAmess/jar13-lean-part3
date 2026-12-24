module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0216
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors019_050
public import FiniteTopologyR865OriginalTenGeometricDonors0240
public import FiniteTopologyR865TenOriginalFirstTwoWindow0098
public import FiniteTopologyR865TenOriginalFirstTwoWindow0124
public import FiniteTopologyR865OriginalTenGeometricDonors0636
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0264
public import FiniteTopologyR865OriginalTenGeometricDonors0296
public import FiniteTopologyR865TenOriginalFirstTwoWindow0055
public import FiniteTopologyR865TenOriginalFirstTwoWindow0090
public import FiniteTopologyR865TenOriginalFirstTwoWindow0095
public import FiniteTopologyR865TenOriginalFirstTwoWindow0096
public import FiniteTopologyR865OriginalTenImmediateOrdTwo016
public import FiniteTopologyR865OriginalTenGeometricDonors0708
public import FiniteTopologyR865OriginalTenGeometricDonors0540
public import FiniteTopologyR865OriginalTenGeometricDonors0792
public import FiniteTopologyR865OriginalTenGeometricDonors1056
public import FiniteTopologyR865OriginalTenGeometricDonors0888
public import FiniteTopologyR865TenOriginalFirstTwoWindow0031
public import FiniteTopologyR865OriginalTenGeometricDonors0712
public import FiniteTopologyR865TenOriginalFirstTwoWindow0021
public import FiniteTopologyR865TenOriginalFirstTwoWindow0105
public import FiniteTopologyR865TenOriginalFirstTwoWindow0099
public import FiniteTopologyR865TenOriginalFirstTwoWindow0038
public import FiniteTopologyR865OriginalTenGeometricDonors1060
public import FiniteTopologyR865TenOriginalFirstTwoWindow0123
public import FiniteTopologyR865TenOriginalFirstTwoWindow0064

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_24_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock24.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock24.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock24.extract 96 104).toList = [[280, 1000, 1008, 0, 0, 0, 768, 768, 0, 0], [304, 768, 1008, 1008, 0, 0, 0, 768, 0, 0], [304, 768, 1008, 976, 0, 0, 0, 768, 0, 0], [304, 768, 1008, 960, 0, 0, 0, 768, 0, 0], [304, 768, 976, 992, 0, 0, 0, 768, 0, 0], [392, 1016, 1016, 0, 0, 640, 768, 0, 0, 0], [392, 1016, 1008, 0, 0, 640, 768, 0, 0, 0], [304, 528, 1008, 1008, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original024_096.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst024_097.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_098.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0098_excludes (r := [304, 768, 1008, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0124_excludes (r := [304, 768, 976, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_101.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original024_102.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_103.first_cover order) after

theorem typed_original_dispositions_24_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock24.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock24.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock24.extract 104 112).toList = [[304, 528, 1008, 976, 0, 0, 0, 768, 0, 0], [304, 528, 1008, 992, 0, 0, 0, 768, 0, 0], [304, 528, 1008, 960, 0, 0, 0, 768, 0, 0], [304, 528, 976, 992, 0, 0, 0, 768, 0, 0], [304, 528, 992, 992, 0, 0, 0, 768, 0, 0], [304, 528, 992, 960, 0, 0, 0, 768, 0, 0], [1008, 984, 1000, 0, 448, 576, 0, 0, 0, 0], [1016, 984, 1000, 0, 448, 576, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0055_excludes (r := [304, 528, 1008, 976, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0090_excludes (r := [304, 528, 1008, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0095_excludes (r := [304, 528, 1008, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0096_excludes (r := [304, 528, 976, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0096_excludes (r := [304, 528, 992, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo016_excludes (r := [304, 528, 992, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_110.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_111.first_cover order) after

theorem typed_original_dispositions_24_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock24.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock24.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock24.extract 112 120).toList = [[1016, 984, 992, 0, 448, 576, 0, 0, 0, 0], [1016, 976, 1000, 0, 448, 576, 0, 0, 0, 0], [784, 96, 1008, 1008, 0, 0, 0, 768, 0, 0], [784, 96, 1008, 944, 0, 0, 0, 768, 0, 0], [784, 96, 1008, 912, 0, 0, 0, 768, 0, 0], [784, 96, 1008, 992, 0, 0, 0, 768, 0, 0], [784, 96, 1008, 928, 0, 0, 0, 768, 0, 0], [784, 96, 944, 976, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_112.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_113.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_114.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_115.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0031_excludes (r := [784, 96, 1008, 912, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_117.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0031_excludes (r := [784, 96, 1008, 928, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0021_excludes (r := [784, 96, 944, 976, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_24_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock24.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock24.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock24.extract 120 128).toList = [[784, 96, 944, 992, 0, 0, 0, 768, 0, 0], [784, 96, 944, 960, 0, 0, 0, 768, 0, 0], [784, 96, 912, 992, 0, 0, 0, 768, 0, 0], [304, 576, 1008, 1008, 0, 0, 0, 768, 0, 0], [304, 576, 1008, 944, 0, 0, 0, 768, 0, 0], [304, 576, 1008, 976, 0, 0, 0, 768, 0, 0], [304, 576, 1008, 912, 0, 0, 0, 768, 0, 0], [304, 576, 1008, 960, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0105_excludes (r := [784, 96, 944, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0099_excludes (r := [784, 96, 944, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0038_excludes (r := [784, 96, 912, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric024_123.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0055_excludes (r := [304, 576, 1008, 944, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0123_excludes (r := [304, 576, 1008, 976, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0064_excludes (r := [304, 576, 1008, 912, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0064_excludes (r := [304, 576, 1008, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_24_096
#print axioms typed_original_dispositions_24_104
#print axioms typed_original_dispositions_24_112
#print axioms typed_original_dispositions_24_120
end FiniteTopology.R865TenTargetReplay
