module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors1112
public import FiniteTopologyR865OriginalTenGeometricDonors0316
public import FiniteTopologyR865OriginalTenGeometricDonors1268
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0036
public import FiniteTopologyR865OriginalTenGeometricDonors0360
public import FiniteTopologyR865TenOriginalFirstTwoWindow0102
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0084
public import FiniteTopologyR865TenOriginalFirstTwoWindow0125
public import FiniteTopologyR865OriginalTenGeometricDonors1656
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1560
public import FiniteTopologyR865OriginalTenGeometricDonors1560
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1532
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1548
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1488
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1556
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1480
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1320
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1408
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1452
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1304
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1276
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1504
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1368
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1204

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_15_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock15.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock15.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock15.extract 64 72).toList = [[800, 96, 992, 992, 992, 0, 0, 768, 0, 0], [800, 96, 992, 992, 928, 0, 0, 768, 0, 0], [800, 96, 992, 992, 960, 0, 0, 768, 0, 0], [800, 96, 992, 928, 928, 0, 0, 768, 0, 0], [800, 96, 992, 928, 960, 0, 0, 768, 0, 0], [800, 96, 992, 960, 960, 0, 0, 768, 0, 0], [800, 96, 928, 928, 960, 0, 0, 768, 0, 0], [800, 96, 928, 960, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric015_064.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric015_065.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric015_066.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_067.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric015_068.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric015_069.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0102_excludes (r := [800, 96, 928, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_071.excludes order after

theorem typed_original_dispositions_15_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock15.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock15.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock15.extract 72 80).toList = [[800, 96, 960, 960, 960, 0, 0, 768, 0, 0], [1008, 1008, 1008, 992, 896, 384, 384, 0, 0, 0], [1008, 1008, 1008, 928, 896, 384, 384, 0, 0, 0], [1008, 1008, 944, 992, 896, 384, 384, 0, 0, 0], [1008, 1008, 944, 928, 896, 384, 384, 0, 0, 0], [1008, 1008, 944, 960, 896, 384, 384, 0, 0, 0], [1008, 1008, 480, 992, 896, 384, 384, 0, 0, 0], [1008, 1008, 480, 928, 896, 384, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0125_excludes (r := [800, 96, 960, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric015_073.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_074.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric015_075.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_076.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_077.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_078.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_079.excludes order after

theorem typed_original_dispositions_15_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock15.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock15.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock15.extract 80 88).toList = [[1008, 1008, 992, 992, 896, 384, 384, 0, 0, 0], [1008, 1008, 992, 928, 896, 384, 384, 0, 0, 0], [1008, 1008, 928, 928, 896, 384, 384, 0, 0, 0], [1008, 1008, 928, 960, 896, 384, 384, 0, 0, 0], [1008, 944, 944, 992, 896, 384, 384, 0, 0, 0], [1008, 944, 944, 960, 896, 384, 384, 0, 0, 0], [1008, 944, 976, 992, 896, 384, 384, 0, 0, 0], [1008, 944, 976, 928, 896, 384, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_080.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_081.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_082.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_083.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_084.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_085.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_086.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_087.excludes order after

theorem typed_original_dispositions_15_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock15.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock15.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock15.extract 88 96).toList = [[1008, 944, 480, 992, 896, 384, 384, 0, 0, 0], [1008, 944, 480, 928, 896, 384, 384, 0, 0, 0], [1008, 944, 480, 960, 896, 384, 384, 0, 0, 0], [1008, 944, 992, 992, 896, 384, 384, 0, 0, 0], [1008, 944, 992, 928, 896, 384, 384, 0, 0, 0], [1008, 944, 992, 960, 896, 384, 384, 0, 0, 0], [1008, 944, 960, 928, 896, 384, 384, 0, 0, 0], [1008, 944, 960, 960, 896, 384, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_088.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_089.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_090.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_091.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_092.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_093.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_094.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_095.excludes order after

#print axioms typed_original_dispositions_15_064
#print axioms typed_original_dispositions_15_072
#print axioms typed_original_dispositions_15_080
#print axioms typed_original_dispositions_15_088
end FiniteTopology.R865TenTargetReplay
