module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors0216
public import FiniteTopologyR865TenOriginalFirstTwoWindow0118
public import FiniteTopologyR865OriginalTenGeometricDonors0308
public import FiniteTopologyR865TenOriginalFirstTwoWindow0101
public import FiniteTopologyR865TenOriginalFirstTwoWindow0123
public import FiniteTopologyR865OriginalTenImmediateOrdTwo021
public import FiniteTopologyR865OriginalTenGeometricDonors1488
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1392
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1372
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1268
public import FiniteTopologyR865OriginalTenImmediateOrdTwo022
public import FiniteTopologyR865OriginalTenGeometricDonors1204
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1036
public import FiniteTopologyR865OriginalTenGeometricDonors0904
public import FiniteTopologyR865OriginalTenGeometricDonors0660
public import FiniteTopologyR865OriginalTenGeometricDonors0732
public import FiniteTopologyR865OriginalTenGeometricDonors1340
public import FiniteTopologyR865OriginalTenGeometricDonors0480
public import FiniteTopologyR865OriginalTenGeometricDonors0564
public import FiniteTopologyR865OriginalTenGeometricDonors1232
public import FiniteTopologyR865OriginalTenGeometricDonors0404
public import FiniteTopologyR865OriginalTenGeometricDonors0504
public import FiniteTopologyR865OriginalTenGeometricDonors0336
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0112
public import FiniteTopologyR865OriginalTenGeometricDonors0312
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors031_110

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_33_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock33.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock33.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock33.extract 96 104).toList = [[864, 96, 288, 928, 960, 0, 0, 768, 0, 0], [864, 96, 288, 960, 960, 0, 0, 768, 0, 0], [864, 288, 576, 992, 992, 0, 0, 768, 0, 0], [864, 288, 576, 992, 928, 0, 0, 768, 0, 0], [864, 288, 576, 928, 928, 0, 0, 768, 0, 0], [864, 288, 576, 928, 960, 0, 0, 768, 0, 0], [1016, 1016, 1016, 960, 192, 768, 0, 0, 0, 0], [1016, 1016, 984, 960, 192, 768, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_096.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0118_excludes (r := [864, 96, 288, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_098.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_099.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0101_excludes (r := [864, 288, 576, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0123_excludes (r := [864, 288, 576, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo021_excludes (r := [1016, 1016, 1016, 960, 192, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo021_excludes (r := [1016, 1016, 984, 960, 192, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_33_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock33.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock33.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock33.extract 104 112).toList = [[1016, 1016, 1008, 960, 192, 768, 0, 0, 0, 0], [1016, 1016, 976, 960, 192, 768, 0, 0, 0, 0], [1016, 1016, 464, 960, 192, 768, 0, 0, 0, 0], [1016, 984, 1000, 960, 192, 768, 0, 0, 0, 0], [1016, 984, 1008, 960, 192, 768, 0, 0, 0, 0], [1016, 984, 992, 960, 192, 768, 0, 0, 0, 0], [1016, 984, 864, 960, 192, 768, 0, 0, 0, 0], [768, 1008, 1008, 1008, 960, 192, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_104.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_105.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original033_106.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo021_excludes (r := [1016, 984, 1000, 960, 192, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original033_108.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original033_109.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo022_excludes (r := [1016, 984, 864, 960, 192, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo022_excludes (r := [768, 1008, 1008, 1008, 960, 192, 0, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_33_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock33.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock33.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock33.extract 112 120).toList = [[768, 1008, 1008, 992, 960, 192, 0, 0, 0, 0], [768, 1008, 1008, 480, 960, 192, 0, 0, 0, 0], [984, 1000, 1008, 960, 192, 768, 0, 0, 0, 0], [960, 1008, 1008, 1008, 192, 768, 0, 0, 0, 0], [960, 1008, 1008, 976, 192, 768, 0, 0, 0, 0], [960, 1008, 1008, 464, 192, 768, 0, 0, 0, 0], [960, 1008, 976, 992, 192, 768, 0, 0, 0, 0], [960, 1008, 976, 864, 192, 768, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_112.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original033_113.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo022_excludes (r := [984, 1000, 1008, 960, 192, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_115.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_116.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_117.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_118.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_119.first_cover order) after

theorem typed_original_dispositions_33_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock33.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock33.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock33.extract 120 128).toList = [[960, 1008, 464, 864, 192, 768, 0, 0, 0, 0], [864, 96, 992, 992, 992, 0, 0, 768, 0, 0], [864, 96, 992, 992, 928, 0, 0, 768, 0, 0], [864, 96, 992, 928, 928, 0, 0, 768, 0, 0], [864, 96, 992, 928, 960, 0, 0, 768, 0, 0], [864, 96, 928, 928, 928, 0, 0, 768, 0, 0], [864, 96, 928, 960, 928, 0, 0, 768, 0, 0], [1008, 1008, 1008, 1008, 896, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_120.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_121.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_122.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_123.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_124.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original033_125.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_126.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst033_127.first_cover_on_original order) after

#print axioms typed_original_dispositions_33_096
#print axioms typed_original_dispositions_33_104
#print axioms typed_original_dispositions_33_112
#print axioms typed_original_dispositions_33_120
end FiniteTopology.R865TenTargetReplay
