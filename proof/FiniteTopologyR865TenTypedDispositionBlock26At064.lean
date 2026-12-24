module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors0548
public import FiniteTopologyR865OriginalTenGeometricDonors1460
public import FiniteTopologyR865OriginalTenGeometricDonors0644
public import FiniteTopologyR865TenSplitMixed026_067Terminal
public import FiniteTopologyR865TenSplitMixed026_068Terminal
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors023_058
public import FiniteTopologyR865OriginalTenGeometricDonors1464
public import FiniteTopologyR865TenSplitMixed026_071Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors0956
public import FiniteTopologyR865OriginalTenGeometricDonors0184
public import FiniteTopologyR865OriginalTenGeometricDonors1644
public import FiniteTopologyR865OriginalTenGeometricDonors1480
public import FiniteTopologyR865OriginalTenGeometricDonors1368
public import FiniteTopologyR865OriginalTenGeometricDonors1376
public import FiniteTopologyR865OriginalTenGeometricDonors0892
public import FiniteTopologyR865OriginalTenGeometricDonors1404
public import FiniteTopologyR865OriginalTenGeometricDonors1332
public import FiniteTopologyR865TenSplitMixed026_083Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors0960
public import FiniteTopologyR865OriginalTenGeometricDonors0188
public import FiniteTopologyR865OriginalTenGeometricDonors1624
public import FiniteTopologyR865OriginalTenGeometricDonors1512
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors036_042
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors003_081
public import FiniteTopologyR865OriginalTenGeometricDonors1024
public import FiniteTopologyR865TenSplitMixed026_095Terminal

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_26_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock26.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock26.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock26.extract 64 72).toList = [[816, 816, 960, 960, 0, 0, 768, 768, 0, 0], [816, 816, 960, 1008, 0, 0, 768, 768, 0, 0], [816, 816, 960, 976, 0, 0, 768, 768, 0, 0], [816, 816, 1008, 1008, 0, 0, 768, 768, 0, 0], [816, 816, 1008, 976, 0, 0, 768, 768, 0, 0], [816, 816, 976, 976, 0, 0, 768, 768, 0, 0], [816, 816, 976, 992, 0, 0, 768, 768, 0, 0], [864, 864, 768, 992, 992, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_064.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_065.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_066.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed026_067.verified_original_disposition
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed026_068.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst026_069.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_070.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed026_071.verified_original_disposition

theorem typed_original_dispositions_26_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock26.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock26.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock26.extract 72 80).toList = [[864, 864, 768, 992, 928, 0, 0, 768, 0, 0], [864, 864, 768, 928, 928, 0, 0, 768, 0, 0], [864, 864, 768, 928, 960, 0, 0, 768, 0, 0], [1020, 1020, 960, 960, 192, 320, 0, 0, 0, 0], [320, 1016, 1016, 960, 960, 192, 0, 0, 0, 0], [192, 320, 1008, 1008, 960, 960, 0, 0, 0, 0], [960, 1016, 1016, 960, 192, 320, 0, 0, 0, 0], [960, 320, 1008, 1008, 960, 192, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_072.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_073.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_074.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_075.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_076.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_077.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_078.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_079.first_cover order) after

theorem typed_original_dispositions_26_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock26.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock26.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock26.extract 80 88).toList = [[912, 912, 992, 992, 0, 384, 640, 0, 0, 0], [912, 912, 992, 1008, 0, 384, 640, 0, 0, 0], [912, 912, 1008, 1008, 0, 384, 640, 0, 0, 0], [864, 864, 288, 992, 992, 0, 0, 768, 0, 0], [864, 864, 288, 992, 928, 0, 0, 768, 0, 0], [864, 864, 288, 992, 960, 0, 0, 768, 0, 0], [864, 864, 288, 928, 928, 0, 0, 768, 0, 0], [864, 864, 288, 928, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_080.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_081.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_082.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed026_083.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_084.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_085.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_086.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_087.first_cover order) after

theorem typed_original_dispositions_26_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock26.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock26.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock26.extract 88 96).toList = [[864, 864, 288, 960, 960, 0, 0, 768, 0, 0], [1020, 1020, 960, 960, 192, 768, 0, 0, 0, 0], [768, 1016, 1016, 960, 960, 192, 0, 0, 0, 0], [192, 768, 1008, 1008, 960, 960, 0, 0, 0, 0], [960, 1016, 1016, 960, 192, 768, 0, 0, 0, 0], [960, 768, 1008, 1008, 960, 192, 0, 0, 0, 0], [960, 960, 1008, 1008, 192, 768, 0, 0, 0, 0], [864, 864, 96, 992, 992, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_088.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_089.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_090.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst026_091.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst026_092.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_093.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_094.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed026_095.verified_original_disposition

#print axioms typed_original_dispositions_26_064
#print axioms typed_original_dispositions_26_072
#print axioms typed_original_dispositions_26_080
#print axioms typed_original_dispositions_26_088
end FiniteTopology.R865TenTargetReplay
