module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1600
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1720
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors006_064
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0624
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors010_121
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0140
public import FiniteTopologyR865OriginalTenGeometricDonors0260
public import FiniteTopologyR865TenOriginalFirstTwoWindow0119
public import FiniteTopologyR865OriginalTenGeometricDonors1396
public import FiniteTopologyR865OriginalTenGeometricDonors1416
public import FiniteTopologyR865OriginalTenGeometricDonors1264
public import FiniteTopologyR865OriginalTenGeometricDonors1308
public import FiniteTopologyR865OriginalTenGeometricDonors1172
public import FiniteTopologyR865OriginalTenGeometricDonors1476
public import FiniteTopologyR865OriginalTenGeometricDonors1352
public import FiniteTopologyR865OriginalTenGeometricDonors1376
public import FiniteTopologyR865OriginalTenGeometricDonors1176
public import FiniteTopologyR865OriginalTenGeometricDonors1108
public import FiniteTopologyR865OriginalTenGeometricDonors0920
public import FiniteTopologyR865OriginalTenGeometricDonors1000
public import FiniteTopologyR865OriginalTenGeometricDonors1160
public import FiniteTopologyR865OriginalTenGeometricDonors0768
public import FiniteTopologyR865OriginalTenGeometricDonors1240

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_12_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock12.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock12.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock12.extract 32 40).toList = [[912, 848, 1008, 1008, 768, 960, 0, 768, 0, 0], [1016, 1000, 1008, 960, 864, 0, 768, 768, 0, 0], [776, 1016, 1016, 0, 0, 768, 768, 768, 0, 0], [776, 1016, 1008, 0, 0, 768, 768, 768, 0, 0], [784, 768, 1008, 1008, 0, 0, 768, 768, 0, 0], [784, 768, 1008, 992, 0, 0, 768, 768, 0, 0], [800, 768, 768, 992, 992, 0, 0, 768, 0, 0], [800, 768, 768, 992, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_032.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_033.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst012_034.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_035.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst012_036.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original012_037.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_038.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0119_excludes (r := [800, 768, 768, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_12_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock12.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock12.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock12.extract 40 48).toList = [[1008, 1016, 1000, 0, 896, 384, 384, 0, 0, 0], [1008, 1016, 936, 0, 896, 384, 384, 0, 0, 0], [1008, 952, 1000, 0, 896, 384, 384, 0, 0, 0], [1008, 952, 968, 0, 896, 384, 384, 0, 0, 0], [1008, 920, 1000, 0, 896, 384, 384, 0, 0, 0], [1016, 1016, 1000, 0, 896, 384, 384, 0, 0, 0], [1016, 1016, 992, 0, 896, 384, 384, 0, 0, 0], [1016, 1016, 936, 0, 896, 384, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_040.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_041.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_042.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_043.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_044.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_045.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_046.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_047.first_cover order) after

theorem typed_original_dispositions_12_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock12.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock12.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock12.extract 48 56).toList = [[1016, 1016, 928, 0, 896, 384, 384, 0, 0, 0], [1016, 944, 1000, 0, 896, 384, 384, 0, 0, 0], [1016, 944, 968, 0, 896, 384, 384, 0, 0, 0], [1016, 952, 1000, 0, 896, 384, 384, 0, 0, 0], [1016, 952, 992, 0, 896, 384, 384, 0, 0, 0], [1016, 952, 968, 0, 896, 384, 384, 0, 0, 0], [1016, 952, 960, 0, 896, 384, 384, 0, 0, 0], [1016, 920, 1000, 0, 896, 384, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_048.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_049.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_050.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_051.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_052.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_053.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_054.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_055.first_cover order) after

theorem typed_original_dispositions_12_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock12.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock12.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock12.extract 56 64).toList = [[1016, 920, 992, 0, 896, 384, 384, 0, 0, 0], [384, 992, 1008, 976, 0, 896, 384, 0, 0, 0], [944, 984, 1000, 0, 896, 384, 384, 0, 0, 0], [384, 992, 944, 976, 0, 896, 384, 0, 0, 0], [384, 1008, 1008, 976, 0, 896, 384, 0, 0, 0], [384, 1008, 1008, 960, 0, 896, 384, 0, 0, 0], [952, 984, 1000, 0, 896, 384, 384, 0, 0, 0], [952, 984, 992, 0, 896, 384, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_056.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_057.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_058.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_059.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_060.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_061.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_062.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric012_063.first_cover order) after

#print axioms typed_original_dispositions_12_032
#print axioms typed_original_dispositions_12_040
#print axioms typed_original_dispositions_12_048
#print axioms typed_original_dispositions_12_056
end FiniteTopology.R865TenTargetReplay
