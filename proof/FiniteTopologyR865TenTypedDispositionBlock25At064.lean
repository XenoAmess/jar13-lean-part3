module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstTwoWindow0105
public import FiniteTopologyR865OriginalTenGeometricDonors0544
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors025_066
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors010_121
public import FiniteTopologyR865OriginalTenGeometricDonors0380
public import FiniteTopologyR865OriginalTenGeometricDonors0464
public import FiniteTopologyR865OriginalTenGeometricDonors0584
public import FiniteTopologyR865OriginalTenGeometricDonors0644
public import FiniteTopologyR865OriginalTenGeometricDonors0548
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0120
public import FiniteTopologyR865TenOriginalFirstTwoWindow0001
public import FiniteTopologyR865OriginalTenGeometricDonors0180
public import FiniteTopologyR865OriginalTenGeometricDonors0012
public import FiniteTopologyR865TenOriginalFirstTwoWindow0065
public import FiniteTopologyR865TenOriginalFirstTwoWindow0023
public import FiniteTopologyR865TenOriginalFirstTwoWindow0097
public import FiniteTopologyR865OriginalTenImmediateOrdTwo016
public import FiniteTopologyR865OriginalTenGeometricDonors0384
public import FiniteTopologyR865OriginalTenGeometricDonors0468
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0632
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1724
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0208
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1668
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1692
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1596
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1716
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1728
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0088

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_25_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock25.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock25.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock25.extract 64 72).toList = [[272, 528, 992, 992, 0, 0, 0, 768, 0, 0], [992, 952, 984, 0, 0, 384, 640, 0, 0, 0], [1016, 952, 984, 0, 0, 384, 640, 0, 0, 0], [1016, 952, 968, 0, 0, 384, 640, 0, 0, 0], [1016, 952, 960, 0, 0, 384, 640, 0, 0, 0], [1016, 936, 976, 0, 0, 384, 640, 0, 0, 0], [1000, 952, 984, 0, 0, 384, 640, 0, 0, 0], [1000, 952, 976, 0, 0, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0105_excludes (r := [272, 528, 992, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_065.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst025_066.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst025_067.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_068.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_069.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_070.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_071.first_cover order) after

theorem typed_original_dispositions_25_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock25.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock25.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock25.extract 72 80).toList = [[24, 1016, 1016, 0, 0, 0, 768, 768, 0, 0], [24, 1016, 1000, 0, 0, 0, 768, 768, 0, 0], [24, 1016, 992, 0, 0, 0, 768, 768, 0, 0], [24, 1000, 1008, 0, 0, 0, 768, 768, 0, 0], [48, 768, 1008, 1008, 0, 0, 0, 768, 0, 0], [48, 768, 1008, 976, 0, 0, 0, 768, 0, 0], [48, 768, 1008, 960, 0, 0, 0, 768, 0, 0], [48, 768, 976, 992, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_072.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_073.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original025_074.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0001_excludes (r := [24, 1000, 1008, 0, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_076.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_077.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0065_excludes (r := [48, 768, 1008, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0023_excludes (r := [48, 768, 976, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_25_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock25.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock25.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock25.extract 80 88).toList = [[272, 544, 1008, 1008, 0, 0, 0, 768, 0, 0], [272, 544, 1008, 976, 0, 0, 0, 768, 0, 0], [272, 544, 1008, 960, 0, 0, 0, 768, 0, 0], [272, 544, 976, 992, 0, 0, 0, 768, 0, 0], [1008, 984, 1000, 0, 192, 768, 0, 0, 0, 0], [1016, 984, 1000, 0, 192, 768, 0, 0, 0, 0], [1016, 984, 992, 0, 192, 768, 0, 0, 0, 0], [768, 960, 960, 960, 960, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_080.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0097_excludes (r := [272, 544, 1008, 976, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo016_excludes (r := [272, 544, 1008, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo016_excludes (r := [272, 544, 976, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_084.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_085.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_086.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original025_087.excludes order after

theorem typed_original_dispositions_25_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock25.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock25.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock25.extract 88 96).toList = [[768, 1016, 1016, 960, 960, 960, 0, 768, 0, 0], [1020, 1020, 768, 960, 960, 960, 0, 768, 0, 0], [768, 960, 1008, 1008, 960, 960, 0, 768, 0, 0], [960, 1016, 1016, 768, 960, 960, 0, 768, 0, 0], [960, 960, 1008, 1008, 768, 960, 0, 768, 0, 0], [768, 1008, 1008, 1008, 960, 960, 0, 768, 0, 0], [1008, 1016, 1016, 768, 960, 960, 0, 768, 0, 0], [1008, 1016, 984, 768, 960, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original025_088.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original025_089.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original025_090.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original025_091.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original025_092.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original025_093.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original025_094.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original025_095.excludes order after

#print axioms typed_original_dispositions_25_064
#print axioms typed_original_dispositions_25_072
#print axioms typed_original_dispositions_25_080
#print axioms typed_original_dispositions_25_088
end FiniteTopology.R865TenTargetReplay
