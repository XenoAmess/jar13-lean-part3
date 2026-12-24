module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors0216
public import FiniteTopologyR865OriginalTenGeometricDonors1488
public import FiniteTopologyR865OriginalTenGeometricDonors1372
public import FiniteTopologyR865OriginalTenGeometricDonors1072
public import FiniteTopologyR865OriginalTenGeometricDonors1292
public import FiniteTopologyR865OriginalTenGeometricDonors1152
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors031_100
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors007_083
public import FiniteTopologyR865OriginalTenGeometricDonors1448
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors026_003
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors036_042
public import FiniteTopologyR865OriginalTenGeometricDonors1204
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1300
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1100
public import FiniteTopologyR865TenOriginalFirstTwoWindow0010
public import FiniteTopologyR865OriginalTenGeometricDonors1312
public import FiniteTopologyR865OriginalTenGeometricDonors1248
public import FiniteTopologyR865OriginalTenGeometricDonors1296
public import FiniteTopologyR865OriginalTenGeometricDonors0904
public import FiniteTopologyR865OriginalTenGeometricDonors1036
public import FiniteTopologyR865OriginalTenGeometricDonors1156
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0692
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1132
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0984
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0932
public import FiniteTopologyR865OriginalTenGeometricDonors1076

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_36_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock36.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock36.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock36.extract 32 40).toList = [[768, 768, 768, 992, 992, 0, 0, 768, 0, 0], [992, 1016, 1016, 0, 0, 768, 768, 768, 0, 0], [992, 1016, 888, 0, 0, 768, 768, 768, 0, 0], [992, 1016, 824, 0, 0, 768, 768, 768, 0, 0], [992, 888, 952, 0, 0, 768, 768, 768, 0, 0], [992, 888, 920, 0, 0, 768, 768, 768, 0, 0], [1016, 1016, 1016, 0, 0, 768, 768, 768, 0, 0], [1016, 1016, 1000, 0, 0, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_032.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_033.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_034.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_035.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_036.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_037.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst036_038.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst036_039.first_cover_on_original order) after

theorem typed_original_dispositions_36_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock36.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock36.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock36.extract 40 48).toList = [[1016, 1016, 864, 0, 0, 768, 768, 768, 0, 0], [1016, 1016, 888, 0, 0, 768, 768, 768, 0, 0], [1016, 1016, 872, 0, 0, 768, 768, 768, 0, 0], [1016, 1016, 824, 0, 0, 768, 768, 768, 0, 0], [1016, 1016, 808, 0, 0, 768, 768, 768, 0, 0], [1016, 1000, 1008, 0, 0, 768, 768, 768, 0, 0], [1016, 1000, 888, 0, 0, 768, 768, 768, 0, 0], [1016, 1000, 880, 0, 0, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_040.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst036_041.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst036_042.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_043.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_044.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_045.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst036_046.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_047.excludes order after

theorem typed_original_dispositions_36_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock36.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock36.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock36.extract 48 56).toList = [[1016, 1000, 824, 0, 0, 768, 768, 768, 0, 0], [1016, 1000, 816, 0, 0, 768, 768, 768, 0, 0], [1016, 864, 952, 0, 0, 768, 768, 768, 0, 0], [1016, 864, 920, 0, 0, 768, 768, 768, 0, 0], [1016, 888, 952, 0, 0, 768, 768, 768, 0, 0], [1016, 888, 936, 0, 0, 768, 768, 768, 0, 0], [1016, 888, 920, 0, 0, 768, 768, 768, 0, 0], [1016, 888, 904, 0, 0, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_048.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0010_excludes (r := [1016, 1000, 816, 0, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_050.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_051.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_052.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_053.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_054.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_055.first_cover order) after

theorem typed_original_dispositions_36_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock36.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock36.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock36.extract 56 64).toList = [[1016, 872, 944, 0, 0, 768, 768, 768, 0, 0], [1016, 872, 920, 0, 0, 768, 768, 768, 0, 0], [1016, 872, 912, 0, 0, 768, 768, 768, 0, 0], [1000, 1008, 888, 0, 0, 768, 768, 768, 0, 0], [1000, 1008, 824, 0, 0, 768, 768, 768, 0, 0], [1000, 888, 952, 0, 0, 768, 768, 768, 0, 0], [1000, 888, 944, 0, 0, 768, 768, 768, 0, 0], [1000, 888, 920, 0, 0, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0010_excludes (r := [1016, 872, 944, 0, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_057.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_058.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_059.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_060.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_061.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original036_062.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric036_063.first_cover order) after

#print axioms typed_original_dispositions_36_032
#print axioms typed_original_dispositions_36_040
#print axioms typed_original_dispositions_36_048
#print axioms typed_original_dispositions_36_056
end FiniteTopology.R865TenTargetReplay
