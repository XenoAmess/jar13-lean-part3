module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors0792
public import FiniteTopologyR865OriginalTenGeometricDonors0744
public import FiniteTopologyR865OriginalTenGeometricDonors0892
public import FiniteTopologyR865OriginalTenGeometricDonors1404
public import FiniteTopologyR865OriginalTenGeometricDonors0544
public import FiniteTopologyR865OriginalTenGeometricDonors0296
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0236
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0200
public import FiniteTopologyR865OriginalTenGeometricDonors0924
public import FiniteTopologyR865OriginalTenGeometricDonors0712
public import FiniteTopologyR865OriginalTenGeometricDonors0832
public import FiniteTopologyR865OriginalTenGeometricDonors0716
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0320
public import FiniteTopologyR865TenOriginalFirstTwoWindow0002
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0340
public import FiniteTopologyR865OriginalTenGeometricDonors0640
public import FiniteTopologyR865TenOriginalFirstTwoWindow0003
public import FiniteTopologyR865OriginalTenGeometricDonors1332
public import FiniteTopologyR865OriginalTenGeometricDonors0464
public import FiniteTopologyR865OriginalTenGeometricDonors0496
public import FiniteTopologyR865OriginalTenGeometricDonors0300
public import FiniteTopologyR865OriginalTenGeometricDonors0332
public import FiniteTopologyR865OriginalTenGeometricDonors0180
public import FiniteTopologyR865OriginalTenGeometricDonors0112
public import FiniteTopologyR865OriginalTenGeometricDonors1020
public import FiniteTopologyR865OriginalTenGeometricDonors0380
public import FiniteTopologyR865OriginalTenGeometricDonors0012
public import FiniteTopologyR865TenOriginalFirstTwoWindow0062

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_25_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock25.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock25.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock25.extract 32 40).toList = [[1016, 984, 864, 0, 0, 0, 768, 768, 0, 0], [1016, 968, 888, 0, 0, 0, 768, 768, 0, 0], [1016, 968, 880, 0, 0, 0, 768, 768, 0, 0], [1016, 888, 952, 0, 0, 0, 768, 768, 0, 0], [1016, 888, 920, 0, 0, 0, 768, 768, 0, 0], [1016, 888, 904, 0, 0, 0, 768, 768, 0, 0], [1016, 856, 936, 0, 0, 0, 768, 768, 0, 0], [1016, 856, 928, 0, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_032.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_033.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_034.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_035.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_036.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_037.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original025_038.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original025_039.excludes order after

theorem typed_original_dispositions_25_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock25.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock25.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock25.extract 40 48).toList = [[984, 1000, 1008, 0, 0, 0, 768, 768, 0, 0], [984, 1000, 888, 0, 0, 0, 768, 768, 0, 0], [984, 1000, 880, 0, 0, 0, 768, 768, 0, 0], [984, 992, 888, 0, 0, 0, 768, 768, 0, 0], [984, 888, 952, 0, 0, 0, 768, 768, 0, 0], [984, 888, 936, 0, 0, 0, 768, 768, 0, 0], [984, 888, 928, 0, 0, 0, 768, 768, 0, 0], [984, 872, 944, 0, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_040.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_041.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_042.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_043.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_044.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original025_045.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0002_excludes (r := [984, 888, 928, 0, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original025_047.excludes order after

theorem typed_original_dispositions_25_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock25.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock25.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock25.extract 48 56).toList = [[968, 888, 952, 0, 0, 0, 768, 768, 0, 0], [968, 888, 944, 0, 0, 0, 768, 768, 0, 0], [768, 1008, 1008, 1008, 0, 0, 0, 768, 0, 0], [768, 1008, 1008, 944, 0, 0, 0, 768, 0, 0], [768, 1008, 1008, 912, 0, 0, 0, 768, 0, 0], [768, 1008, 944, 976, 0, 0, 0, 768, 0, 0], [768, 1008, 944, 960, 0, 0, 0, 768, 0, 0], [768, 944, 976, 992, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_048.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0003_excludes (r := [968, 888, 944, 0, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_050.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_051.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_052.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_053.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_054.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_055.first_cover order) after

theorem typed_original_dispositions_25_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock25.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock25.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock25.extract 56 64).toList = [[264, 1016, 1016, 0, 0, 0, 768, 768, 0, 0], [264, 1016, 1008, 0, 0, 0, 768, 768, 0, 0], [272, 768, 1008, 1008, 0, 0, 0, 768, 0, 0], [272, 768, 1008, 992, 0, 0, 0, 768, 0, 0], [1020, 1020, 0, 0, 384, 640, 768, 0, 0, 0], [768, 1016, 1016, 0, 0, 384, 640, 0, 0, 0], [272, 528, 1008, 1008, 0, 0, 0, 768, 0, 0], [272, 528, 1008, 992, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_056.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_057.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_058.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_059.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_060.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_061.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric025_062.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0062_excludes (r := [272, 528, 1008, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_25_032
#print axioms typed_original_dispositions_25_040
#print axioms typed_original_dispositions_25_048
#print axioms typed_original_dispositions_25_056
end FiniteTopology.R865TenTargetReplay
