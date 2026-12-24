module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0884
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0904
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0644
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0844
public import FiniteTopologyR865OriginalTenGeometricDonors1708
public import FiniteTopologyR865OriginalTenGeometricDonors1632
public import FiniteTopologyR865TenOriginalFirstTwoWindow0042
public import FiniteTopologyR865OriginalTenGeometricDonors1640
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1592
public import FiniteTopologyR865OriginalTenGeometricDonors1564
public import FiniteTopologyR865OriginalTenGeometricDonors0620
public import FiniteTopologyR865OriginalTenGeometricDonors0864
public import FiniteTopologyR865OriginalTenGeometricDonors0700
public import FiniteTopologyR865OriginalTenGeometricDonors0828
public import FiniteTopologyR865TenSplitMixed016_080Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors1456
public import FiniteTopologyR865OriginalTenGeometricDonors1460
public import FiniteTopologyR865OriginalTenGeometricDonors0624
public import FiniteTopologyR865OriginalTenGeometricDonors1672
public import FiniteTopologyR865OriginalTenGeometricDonors1728
public import FiniteTopologyR865OriginalTenGeometricDonors1656
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0096
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0356
public import FiniteTopologyR865OriginalTenGeometricDonors1696
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0220
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1660

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_16_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock16.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock16.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock16.extract 64 72).toList = [[1008, 944, 976, 976, 0, 896, 384, 0, 0, 0], [1008, 944, 976, 960, 0, 896, 384, 0, 0, 0], [1008, 944, 976, 464, 0, 896, 384, 0, 0, 0], [1008, 944, 960, 960, 0, 896, 384, 0, 0, 0], [1008, 944, 960, 464, 0, 896, 384, 0, 0, 0], [1000, 1016, 1016, 800, 992, 0, 0, 768, 0, 0], [984, 1008, 1016, 0, 832, 960, 0, 768, 0, 0], [984, 1008, 1000, 0, 832, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_064.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_065.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_066.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_067.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_068.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_069.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_070.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0042_excludes (r := [984, 1008, 1000, 0, 832, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_16_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock16.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock16.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock16.extract 72 80).toList = [[984, 1016, 1016, 0, 832, 960, 0, 768, 0, 0], [984, 1016, 1000, 0, 832, 960, 0, 768, 0, 0], [1000, 1016, 1008, 800, 960, 0, 0, 768, 0, 0], [944, 944, 976, 976, 0, 896, 384, 0, 0, 0], [944, 944, 976, 960, 0, 896, 384, 0, 0, 0], [944, 944, 976, 464, 0, 896, 384, 0, 0, 0], [944, 944, 960, 960, 0, 896, 384, 0, 0, 0], [944, 944, 960, 464, 0, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_072.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_073.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_074.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_075.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_076.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_077.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_078.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_079.first_cover order) after

theorem typed_original_dispositions_16_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock16.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock16.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock16.extract 80 88).toList = [[800, 992, 992, 992, 992, 0, 0, 768, 0, 0], [800, 992, 992, 992, 928, 0, 0, 768, 0, 0], [800, 992, 992, 992, 960, 0, 0, 768, 0, 0], [800, 992, 992, 928, 928, 0, 0, 768, 0, 0], [800, 992, 992, 928, 960, 0, 0, 768, 0, 0], [800, 992, 992, 960, 960, 0, 0, 768, 0, 0], [800, 1016, 1016, 992, 992, 0, 0, 768, 0, 0], [1020, 1020, 800, 992, 992, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed016_080.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_081.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_082.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_083.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_084.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_085.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_086.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_087.first_cover order) after

theorem typed_original_dispositions_16_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock16.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock16.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock16.extract 88 96).toList = [[992, 1016, 1016, 800, 992, 0, 0, 768, 0, 0], [800, 992, 928, 928, 960, 0, 0, 768, 0, 0], [800, 992, 928, 960, 960, 0, 0, 768, 0, 0], [968, 1008, 1016, 0, 832, 960, 0, 768, 0, 0], [968, 1016, 1016, 0, 832, 960, 0, 768, 0, 0], [832, 976, 1008, 1008, 0, 960, 0, 768, 0, 0], [800, 992, 960, 960, 960, 0, 0, 768, 0, 0], [800, 1016, 1016, 992, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_088.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_089.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_090.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_091.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_092.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_093.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_094.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_095.excludes order after

#print axioms typed_original_dispositions_16_064
#print axioms typed_original_dispositions_16_072
#print axioms typed_original_dispositions_16_080
#print axioms typed_original_dispositions_16_088
end FiniteTopology.R865TenTargetReplay
