module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstTwoWindow0008
public import FiniteTopologyR865OriginalTenGeometricDonors0980
public import FiniteTopologyR865TenOriginalFirstTwoWindow0006
public import FiniteTopologyR865OriginalTenGeometricDonors1252
public import FiniteTopologyR865OriginalTenGeometricDonors1304
public import FiniteTopologyR865OriginalTenGeometricDonors1168
public import FiniteTopologyR865OriginalTenGeometricDonors1080
public import FiniteTopologyR865OriginalTenGeometricDonors1236
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0820
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0612
public import FiniteTopologyR865OriginalTenGeometricDonors0836
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0672
public import FiniteTopologyR865OriginalTenGeometricDonors0592
public import FiniteTopologyR865OriginalTenGeometricDonors0340
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0188
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0788
public import FiniteTopologyR865OriginalTenGeometricDonors0736
public import FiniteTopologyR865OriginalTenGeometricDonors0828
public import FiniteTopologyR865OriginalTenGeometricDonors0504
public import FiniteTopologyR865OriginalTenGeometricDonors0484
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0252
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0776
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0700
public import FiniteTopologyR865OriginalTenGeometricDonors0984

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_00_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock00.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock00.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock00.extract 32 40).toList = [[1008, 952, 968, 0, 384, 640, 384, 0, 0, 0], [1008, 984, 936, 0, 384, 640, 384, 0, 0, 0], [1008, 984, 680, 0, 384, 640, 384, 0, 0, 0], [1016, 1016, 984, 0, 384, 640, 384, 0, 0, 0], [1016, 1016, 976, 0, 384, 640, 384, 0, 0, 0], [1016, 1016, 920, 0, 384, 640, 384, 0, 0, 0], [1016, 1016, 912, 0, 384, 640, 384, 0, 0, 0], [1016, 944, 984, 0, 384, 640, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0008_excludes (r := [1008, 952, 968, 0, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_033.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0006_excludes (r := [1008, 984, 680, 0, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_035.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_036.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_037.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_038.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_039.first_cover order) after

theorem typed_original_dispositions_00_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock00.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock00.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock00.extract 40 48).toList = [[1016, 944, 968, 0, 384, 640, 384, 0, 0, 0], [1016, 952, 984, 0, 384, 640, 384, 0, 0, 0], [1016, 952, 976, 0, 384, 640, 384, 0, 0, 0], [1016, 952, 968, 0, 384, 640, 384, 0, 0, 0], [1016, 952, 960, 0, 384, 640, 384, 0, 0, 0], [1016, 984, 936, 0, 384, 640, 384, 0, 0, 0], [1016, 984, 928, 0, 384, 640, 384, 0, 0, 0], [1016, 984, 680, 0, 384, 640, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0008_excludes (r := [1016, 944, 968, 0, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_041.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_042.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_043.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_044.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_045.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_046.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_047.first_cover order) after

theorem typed_original_dispositions_00_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock00.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock00.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock00.extract 48 56).toList = [[1016, 976, 936, 0, 384, 640, 384, 0, 0, 0], [1016, 976, 680, 0, 384, 640, 384, 0, 0, 0], [384, 992, 1008, 944, 0, 384, 640, 0, 0, 0], [384, 992, 944, 976, 0, 384, 640, 0, 0, 0], [384, 992, 944, 720, 0, 384, 640, 0, 0, 0], [944, 1000, 984, 0, 384, 640, 384, 0, 0, 0], [384, 1008, 1008, 944, 0, 384, 640, 0, 0, 0], [384, 1008, 1008, 928, 0, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_048.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_049.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_050.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_051.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_052.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_053.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_054.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_055.first_cover order) after

theorem typed_original_dispositions_00_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock00.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock00.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock00.extract 56 64).toList = [[384, 1008, 944, 976, 0, 384, 640, 0, 0, 0], [384, 1008, 944, 960, 0, 384, 640, 0, 0, 0], [384, 1008, 944, 720, 0, 384, 640, 0, 0, 0], [384, 1008, 928, 976, 0, 384, 640, 0, 0, 0], [384, 1008, 928, 720, 0, 384, 640, 0, 0, 0], [952, 1000, 984, 0, 384, 640, 384, 0, 0, 0], [952, 1000, 976, 0, 384, 640, 384, 0, 0, 0], [272, 960, 1008, 1008, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_056.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_057.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_058.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_059.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_060.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_061.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_062.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_063.first_cover order) after

#print axioms typed_original_dispositions_00_032
#print axioms typed_original_dispositions_00_040
#print axioms typed_original_dispositions_00_048
#print axioms typed_original_dispositions_00_056
end FiniteTopology.R865TenTargetReplay
