module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors0768
public import FiniteTopologyR865OriginalTenGeometricDonors0772
public import FiniteTopologyR865OriginalTenGeometricDonors1112
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0740
public import FiniteTopologyR865OriginalTenGeometricDonors0860
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0448
public import FiniteTopologyR865OriginalTenGeometricDonors0608
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0248
public import FiniteTopologyR865TenSplitMixed012_073Terminal
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors007_062
public import FiniteTopologyR865OriginalTenGeometricDonors1536
public import FiniteTopologyR865OriginalTenGeometricDonors1496
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0872
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0604
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0712
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0536
public import FiniteTopologyR865OriginalTenGeometricDonors1264
public import FiniteTopologyR865OriginalTenGeometricDonors0412
public import FiniteTopologyR865OriginalTenGeometricDonors1320
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0304
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0292
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0624
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0608
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0452
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0176

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_12_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock12.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock12.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock12.extract 64 72).toList = [[384, 1008, 944, 976, 0, 896, 384, 0, 0, 0], [384, 1008, 944, 960, 0, 896, 384, 0, 0, 0], [784, 960, 1008, 1008, 0, 0, 768, 768, 0, 0], [784, 960, 1008, 992, 0, 0, 768, 768, 0, 0], [784, 960, 1008, 880, 0, 0, 768, 768, 0, 0], [784, 960, 1008, 864, 0, 0, 768, 768, 0, 0], [784, 960, 992, 880, 0, 0, 768, 768, 0, 0], [784, 960, 880, 944, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_064.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_065.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_066.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_067.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_068.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_069.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_070.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_071.first_cover order) after

theorem typed_original_dispositions_12_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock12.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock12.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock12.extract 72 80).toList = [[784, 960, 880, 928, 0, 0, 768, 768, 0, 0], [784, 1008, 1008, 1008, 0, 0, 768, 768, 0, 0], [784, 1008, 1008, 976, 0, 0, 768, 768, 0, 0], [784, 1008, 1008, 992, 0, 0, 768, 768, 0, 0], [784, 1008, 1008, 880, 0, 0, 768, 768, 0, 0], [784, 1008, 1008, 848, 0, 0, 768, 768, 0, 0], [784, 1008, 1008, 864, 0, 0, 768, 768, 0, 0], [784, 1008, 976, 992, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_072.excludes order after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed012_073.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst012_074.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst012_075.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_076.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_077.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_078.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_079.excludes order after

theorem typed_original_dispositions_12_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock12.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock12.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock12.extract 80 88).toList = [[784, 1008, 976, 880, 0, 0, 768, 768, 0, 0], [784, 1008, 976, 864, 0, 0, 768, 768, 0, 0], [784, 1008, 992, 992, 0, 0, 768, 768, 0, 0], [784, 1008, 992, 880, 0, 0, 768, 768, 0, 0], [784, 1008, 992, 848, 0, 0, 768, 768, 0, 0], [784, 1008, 992, 864, 0, 0, 768, 768, 0, 0], [784, 1008, 880, 944, 0, 0, 768, 768, 0, 0], [784, 1008, 880, 912, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_080.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_081.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_082.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_083.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_084.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_085.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_086.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_087.first_cover order) after

theorem typed_original_dispositions_12_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock12.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock12.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock12.extract 88 96).toList = [[784, 1008, 880, 928, 0, 0, 768, 768, 0, 0], [784, 1008, 848, 928, 0, 0, 768, 768, 0, 0], [784, 1008, 864, 928, 0, 0, 768, 768, 0, 0], [784, 976, 992, 992, 0, 0, 768, 768, 0, 0], [784, 976, 992, 880, 0, 0, 768, 768, 0, 0], [784, 976, 992, 864, 0, 0, 768, 768, 0, 0], [784, 976, 880, 944, 0, 0, 768, 768, 0, 0], [784, 976, 880, 928, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_088.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_089.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_090.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_091.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_092.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_093.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_094.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_095.excludes order after

#print axioms typed_original_dispositions_12_064
#print axioms typed_original_dispositions_12_072
#print axioms typed_original_dispositions_12_080
#print axioms typed_original_dispositions_12_088
end FiniteTopology.R865TenTargetReplay
