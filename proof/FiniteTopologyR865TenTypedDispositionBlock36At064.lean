module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstTwoWindow0006
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0740
public import FiniteTopologyR865OriginalTenGeometricDonors0904
public import FiniteTopologyR865OriginalTenGeometricDonors0812
public import FiniteTopologyR865OriginalTenGeometricDonors1156
public import FiniteTopologyR865OriginalTenGeometricDonors0568
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors032_069
public import FiniteTopologyR865OriginalTenGeometricDonors1036
public import FiniteTopologyR865OriginalTenGeometricDonors0908
public import FiniteTopologyR865OriginalTenGeometricDonors0836
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0772
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0440
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0204
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0464
public import FiniteTopologyR865OriginalTenGeometricDonors0480
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0252
public import FiniteTopologyR865OriginalTenGeometricDonors0408
public import FiniteTopologyR865TenOldFirstTwo036_088
public import FiniteTopologyR865OriginalTenGeometricDonors1724
public import FiniteTopologyR865OriginalTenGeometricDonors1700
public import FiniteTopologyR865OriginalTenGeometricDonors1728
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1616
public import FiniteTopologyR865OriginalTenGeometricDonors1676
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0660
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1588

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_36_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock36.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock36.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock36.extract 64 72).toList = [[1000, 888, 912, 0, 0, 768, 768, 768, 0, 0], [1000, 880, 920, 0, 0, 768, 768, 768, 0, 0], [768, 960, 1008, 1008, 0, 0, 768, 768, 0, 0], [768, 960, 1008, 880, 0, 0, 768, 768, 0, 0], [864, 952, 984, 0, 0, 768, 768, 768, 0, 0], [768, 960, 880, 944, 0, 0, 768, 768, 0, 0], [768, 1008, 1008, 1008, 0, 0, 768, 768, 0, 0], [768, 1008, 1008, 976, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0006_excludes (r := [1000, 888, 912, 0, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_065.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_066.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_067.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_068.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_069.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst036_070.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_071.first_cover order) after

theorem typed_original_dispositions_36_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock36.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock36.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock36.extract 72 80).toList = [[768, 1008, 1008, 880, 0, 0, 768, 768, 0, 0], [768, 1008, 1008, 848, 0, 0, 768, 768, 0, 0], [768, 1008, 976, 992, 0, 0, 768, 768, 0, 0], [768, 1008, 976, 880, 0, 0, 768, 768, 0, 0], [768, 1008, 976, 864, 0, 0, 768, 768, 0, 0], [888, 952, 984, 0, 0, 768, 768, 768, 0, 0], [888, 952, 968, 0, 0, 768, 768, 768, 0, 0], [888, 936, 976, 0, 0, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_072.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_073.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_074.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_075.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_076.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_077.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_078.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0006_excludes (r := [888, 936, 976, 0, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_36_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock36.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock36.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock36.extract 80 88).toList = [[768, 1008, 880, 944, 0, 0, 768, 768, 0, 0], [768, 1008, 880, 912, 0, 0, 768, 768, 0, 0], [768, 1008, 848, 928, 0, 0, 768, 768, 0, 0], [768, 976, 992, 880, 0, 0, 768, 768, 0, 0], [768, 976, 880, 944, 0, 0, 768, 768, 0, 0], [768, 976, 880, 928, 0, 0, 768, 768, 0, 0], [768, 768, 992, 992, 992, 0, 0, 768, 0, 0], [768, 768, 992, 992, 928, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_080.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_081.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_082.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_083.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_084.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_085.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_086.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_087.first_cover order) after

theorem typed_original_dispositions_36_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock36.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock36.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock36.extract 88 96).toList = [[768, 768, 992, 928, 960, 0, 0, 768, 0, 0], [1008, 1008, 1008, 1008, 896, 896, 384, 0, 0, 0], [1008, 1008, 1008, 944, 896, 896, 384, 0, 0, 0], [1008, 1008, 1008, 976, 896, 896, 384, 0, 0, 0], [1008, 1008, 1008, 960, 896, 896, 384, 0, 0, 0], [1008, 1008, 944, 944, 896, 896, 384, 0, 0, 0], [1008, 1008, 944, 976, 896, 896, 384, 0, 0, 0], [1008, 1008, 944, 960, 896, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.oldFirstTwo_036_088_excludes order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_089.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_090.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_091.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_092.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_093.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_094.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_095.excludes order after

#print axioms typed_original_dispositions_36_064
#print axioms typed_original_dispositions_36_072
#print axioms typed_original_dispositions_36_080
#print axioms typed_original_dispositions_36_088
end FiniteTopology.R865TenTargetReplay
