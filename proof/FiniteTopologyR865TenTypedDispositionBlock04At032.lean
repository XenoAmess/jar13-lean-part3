module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors005_023
public import FiniteTopologyR865OriginalTenGeometricDonors1528
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors004_021
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors032_037
public import FiniteTopologyR865OriginalTenGeometricDonors1520
public import FiniteTopologyR865OriginalTenGeometricDonors1428
public import FiniteTopologyR865OriginalTenGeometricDonors1492
public import FiniteTopologyR865OriginalTenGeometricDonors1236
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1244
public import FiniteTopologyR865OriginalTenGeometricDonors1504
public import FiniteTopologyR865OriginalTenGeometricDonors1256
public import FiniteTopologyR865OriginalTenGeometricDonors1384
public import FiniteTopologyR865OriginalTenGeometricDonors1388
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1332
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1220
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1400
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1196
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors029_031
public import FiniteTopologyR865TenOriginalFirstTwoWindow0018
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0788
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors003_094
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1252
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0824
public import FiniteTopologyR865OriginalTenGeometricDonors1344
public import FiniteTopologyR865OriginalTenGeometricDonors1088

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_04_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock04.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock04.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock04.extract 32 40).toList = [[1016, 1016, 1016, 0, 896, 896, 384, 0, 0, 0], [1016, 1016, 944, 0, 896, 896, 384, 0, 0, 0], [1016, 1016, 952, 0, 896, 896, 384, 0, 0, 0], [1016, 1016, 976, 0, 896, 896, 384, 0, 0, 0], [1016, 1016, 984, 0, 896, 896, 384, 0, 0, 0], [1016, 1016, 920, 0, 896, 896, 384, 0, 0, 0], [1016, 1016, 968, 0, 896, 896, 384, 0, 0, 0], [1016, 1016, 960, 0, 896, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst004_032.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_033.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst004_034.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_035.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst004_036.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_037.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_038.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_039.first_cover order) after

theorem typed_original_dispositions_04_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock04.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock04.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock04.extract 40 48).toList = [[1016, 1016, 456, 0, 896, 896, 384, 0, 0, 0], [1016, 944, 984, 0, 896, 896, 384, 0, 0, 0], [1016, 944, 968, 0, 896, 896, 384, 0, 0, 0], [1016, 944, 456, 0, 896, 896, 384, 0, 0, 0], [1016, 952, 976, 0, 896, 896, 384, 0, 0, 0], [1016, 952, 984, 0, 896, 896, 384, 0, 0, 0], [1016, 952, 968, 0, 896, 896, 384, 0, 0, 0], [1016, 952, 960, 0, 896, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_040.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_041.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_042.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_043.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_044.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_045.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_046.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_047.first_cover order) after

theorem typed_original_dispositions_04_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock04.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock04.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock04.extract 48 56).toList = [[1016, 952, 456, 0, 896, 896, 384, 0, 0, 0], [1016, 976, 1000, 0, 896, 896, 384, 0, 0, 0], [1016, 976, 936, 0, 896, 896, 384, 0, 0, 0], [1016, 984, 1000, 0, 896, 896, 384, 0, 0, 0], [1016, 984, 936, 0, 896, 896, 384, 0, 0, 0], [384, 992, 1008, 1008, 0, 896, 896, 0, 0, 0], [384, 992, 1008, 944, 0, 896, 896, 0, 0, 0], [944, 984, 1000, 0, 896, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_048.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_049.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_050.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_051.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_052.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst004_053.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_054.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0018_excludes (r := [944, 984, 1000, 0, 896, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_04_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock04.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock04.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock04.extract 56 64).toList = [[384, 992, 944, 976, 0, 896, 896, 0, 0, 0], [384, 1008, 1008, 1008, 0, 896, 896, 0, 0, 0], [384, 1008, 1008, 944, 0, 896, 896, 0, 0, 0], [952, 976, 1000, 0, 896, 896, 384, 0, 0, 0], [952, 984, 1000, 0, 896, 896, 384, 0, 0, 0], [384, 1008, 944, 976, 0, 896, 896, 0, 0, 0], [896, 992, 1008, 1008, 0, 896, 384, 0, 0, 0], [896, 992, 1008, 944, 0, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_056.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst004_057.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_058.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0018_excludes (r := [952, 976, 1000, 0, 896, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_060.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original004_061.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_062.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric004_063.first_cover order) after

#print axioms typed_original_dispositions_04_032
#print axioms typed_original_dispositions_04_040
#print axioms typed_original_dispositions_04_048
#print axioms typed_original_dispositions_04_056
end FiniteTopology.R865TenTargetReplay
