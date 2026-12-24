module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors037_064
public import FiniteTopologyR865OriginalTenGeometricDonors1668
public import FiniteTopologyR865OriginalTenGeometricDonors1208
public import FiniteTopologyR865OriginalTenGeometricDonors1300
public import FiniteTopologyR865OriginalTenGeometricDonors1616
public import FiniteTopologyR865OriginalTenGeometricDonors1040
public import FiniteTopologyR865OriginalTenGeometricDonors0928
public import FiniteTopologyR865OriginalTenGeometricDonors1044
public import FiniteTopologyR865OriginalTenGeometricDonors1748
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0964
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1180
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1040
public import FiniteTopologyR865OriginalTenGeometricDonors1156
public import FiniteTopologyR865OriginalTenGeometricDonors1076
public import FiniteTopologyR865OriginalTenGeometricDonors0912
public import FiniteTopologyR865OriginalTenGeometricDonors1580
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0732
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0736
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0808
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0616
public import FiniteTopologyR865OriginalTenGeometricDonors1636
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0492

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_37_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock37.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock37.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock37.extract 96 104).toList = [[1008, 1008, 976, 976, 0, 0, 768, 768, 0, 0], [1008, 1008, 976, 992, 0, 0, 768, 768, 0, 0], [1008, 1008, 976, 880, 0, 0, 768, 768, 0, 0], [1008, 1008, 976, 848, 0, 0, 768, 768, 0, 0], [1008, 1008, 976, 864, 0, 0, 768, 768, 0, 0], [1008, 1008, 880, 880, 0, 0, 768, 768, 0, 0], [1008, 1008, 880, 848, 0, 0, 768, 768, 0, 0], [1008, 1008, 880, 944, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst037_096.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst037_097.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_098.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_099.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_100.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_101.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_102.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_103.first_cover order) after

theorem typed_original_dispositions_37_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock37.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock37.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock37.extract 104 112).toList = [[1008, 1008, 880, 912, 0, 0, 768, 768, 0, 0], [1008, 1008, 848, 848, 0, 0, 768, 768, 0, 0], [1008, 1008, 848, 864, 0, 0, 768, 768, 0, 0], [1008, 1008, 848, 912, 0, 0, 768, 768, 0, 0], [1008, 1008, 848, 928, 0, 0, 768, 768, 0, 0], [1020, 1020, 1008, 1008, 0, 0, 768, 768, 0, 0], [1008, 976, 976, 880, 0, 0, 768, 768, 0, 0], [1008, 976, 976, 864, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_104.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_105.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_106.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_107.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_108.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_109.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_110.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original037_111.excludes order after

theorem typed_original_dispositions_37_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock37.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock37.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock37.extract 112 120).toList = [[1008, 976, 992, 976, 0, 0, 768, 768, 0, 0], [1008, 976, 992, 880, 0, 0, 768, 768, 0, 0], [1008, 976, 992, 848, 0, 0, 768, 768, 0, 0], [1008, 976, 880, 880, 0, 0, 768, 768, 0, 0], [1008, 976, 880, 848, 0, 0, 768, 768, 0, 0], [1008, 976, 880, 864, 0, 0, 768, 768, 0, 0], [1008, 976, 880, 944, 0, 0, 768, 768, 0, 0], [1008, 976, 880, 912, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original037_112.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_113.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original037_114.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_115.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_116.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_117.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_118.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_119.first_cover order) after

theorem typed_original_dispositions_37_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock37.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock37.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock37.extract 120 128).toList = [[1008, 976, 880, 928, 0, 0, 768, 768, 0, 0], [1008, 976, 864, 848, 0, 0, 768, 768, 0, 0], [1008, 976, 864, 864, 0, 0, 768, 768, 0, 0], [1008, 976, 864, 912, 0, 0, 768, 768, 0, 0], [1008, 976, 864, 928, 0, 0, 768, 768, 0, 0], [1000, 1016, 1016, 0, 992, 0, 768, 768, 0, 0], [1008, 880, 880, 912, 0, 0, 768, 768, 0, 0], [1008, 880, 944, 880, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_120.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original037_121.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original037_122.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original037_123.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original037_124.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric037_125.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original037_126.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original037_127.excludes order after

#print axioms typed_original_dispositions_37_096
#print axioms typed_original_dispositions_37_104
#print axioms typed_original_dispositions_37_112
#print axioms typed_original_dispositions_37_120
end FiniteTopology.R865TenTargetReplay
