module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors0960
public import FiniteTopologyR865OriginalTenGeometricDonors0824
public import FiniteTopologyR865OriginalTenGeometricDonors1140
public import FiniteTopologyR865OriginalTenGeometricDonors1696
public import FiniteTopologyR865OriginalTenGeometricDonors1684
public import FiniteTopologyR865OriginalTenGeometricDonors1688
public import FiniteTopologyR865OriginalTenGeometricDonors1592
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors003_094
public import FiniteTopologyR865OriginalTenGeometricDonors1556
public import FiniteTopologyR865OriginalTenImmediateOrdTwo016
public import FiniteTopologyR865OriginalTenGeometricDonors1644
public import FiniteTopologyR865OriginalTenGeometricDonors1420
public import FiniteTopologyR865OriginalTenGeometricDonors1668
public import FiniteTopologyR865OriginalTenGeometricDonors1196
public import FiniteTopologyR865TenSplitMixed026_113Terminal
public import FiniteTopologyR865TenSplitMixed026_114Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors1220
public import FiniteTopologyR865OriginalTenGeometricDonors0384
public import FiniteTopologyR865OriginalTenGeometricDonors1732
public import FiniteTopologyR865OriginalTenGeometricDonors1752
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1536
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1468
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1292
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0652
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1756
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1744
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1664

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_26_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock26.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock26.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock26.extract 96 104).toList = [[864, 864, 96, 992, 928, 0, 0, 768, 0, 0], [864, 864, 96, 928, 928, 0, 0, 768, 0, 0], [864, 864, 96, 928, 960, 0, 0, 768, 0, 0], [1016, 1016, 1016, 960, 960, 192, 0, 0, 0, 0], [1016, 1016, 984, 960, 960, 192, 0, 0, 0, 0], [1016, 1016, 1000, 960, 960, 192, 0, 0, 0, 0], [1016, 1016, 992, 960, 960, 192, 0, 0, 0, 0], [1016, 1016, 480, 960, 960, 192, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_096.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_097.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_098.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_099.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_100.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_101.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_102.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_103.first_cover order) after

theorem typed_original_dispositions_26_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock26.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock26.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock26.extract 104 112).toList = [[1016, 984, 1000, 960, 960, 192, 0, 0, 0, 0], [1016, 984, 992, 960, 960, 192, 0, 0, 0, 0], [1016, 984, 480, 960, 960, 192, 0, 0, 0, 0], [1016, 1000, 1008, 960, 960, 192, 0, 0, 0, 0], [192, 1008, 1008, 1008, 960, 960, 0, 0, 0, 0], [984, 1000, 1008, 960, 960, 192, 0, 0, 0, 0], [960, 1008, 1008, 1008, 960, 192, 0, 0, 0, 0], [960, 1008, 1008, 992, 960, 192, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_104.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst026_105.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_106.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo016_excludes (r := [1016, 1000, 1008, 960, 960, 192, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_108.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo016_excludes (r := [984, 1000, 1008, 960, 960, 192, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_110.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_111.first_cover order) after

theorem typed_original_dispositions_26_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock26.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock26.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock26.extract 112 120).toList = [[960, 1008, 1008, 480, 960, 192, 0, 0, 0, 0], [864, 864, 992, 992, 992, 0, 0, 768, 0, 0], [864, 864, 992, 992, 928, 0, 0, 768, 0, 0], [864, 864, 992, 928, 928, 0, 0, 768, 0, 0], [864, 864, 992, 928, 960, 0, 0, 768, 0, 0], [864, 864, 928, 928, 928, 0, 0, 768, 0, 0], [864, 864, 928, 960, 928, 0, 0, 768, 0, 0], [1008, 1008, 1008, 1008, 960, 960, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_112.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed026_113.verified_original_disposition
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed026_114.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_115.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_116.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_117.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_118.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_119.first_cover order) after

theorem typed_original_dispositions_26_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock26.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock26.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock26.extract 120 128).toList = [[1020, 1020, 1008, 1008, 960, 960, 0, 0, 0, 0], [992, 992, 992, 992, 960, 896, 384, 0, 0, 0], [992, 992, 992, 960, 960, 896, 384, 0, 0, 0], [992, 992, 960, 960, 960, 896, 384, 0, 0, 0], [1020, 1020, 992, 992, 960, 896, 384, 0, 0, 0], [960, 1016, 1016, 992, 992, 896, 384, 0, 0, 0], [992, 1016, 1016, 992, 960, 896, 384, 0, 0, 0], [976, 976, 1008, 1008, 832, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_120.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original026_121.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original026_122.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original026_123.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original026_124.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original026_125.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original026_126.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original026_127.excludes order after

#print axioms typed_original_dispositions_26_096
#print axioms typed_original_dispositions_26_104
#print axioms typed_original_dispositions_26_112
#print axioms typed_original_dispositions_26_120
end FiniteTopology.R865TenTargetReplay
