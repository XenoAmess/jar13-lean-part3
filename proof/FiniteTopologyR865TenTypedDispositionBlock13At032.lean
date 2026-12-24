module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstTwoWindow0104
public import FiniteTopologyR865OriginalTenGeometricDonors0104
public import FiniteTopologyR865TenOriginalFirstTwoWindow0083
public import FiniteTopologyR865OriginalTenGeometricDonors0004
public import FiniteTopologyR865TenOriginalFirstTwoWindow0067
public import FiniteTopologyR865TenOriginalFirstTwoWindow0058
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1500
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1408
public import FiniteTopologyR865TenOriginalFirstTwoWindow0020
public import FiniteTopologyR865TenOriginalFirstTwoWindow0024
public import FiniteTopologyR865OriginalTenGeometricDonors1352
public import FiniteTopologyR865TenOriginalFirstTwoWindow0015
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1300
public import FiniteTopologyR865TenOriginalFirstTwoWindow0019
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1028
public import FiniteTopologyR865OriginalTenImmediateOrdTwo007
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1528
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1444
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1452
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1312
public import FiniteTopologyR865TenOriginalFirstTwoWindow0025
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1364
public import FiniteTopologyR865OriginalTenGeometricDonors1400
public import FiniteTopologyR865OriginalTenGeometricDonors1268
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1112
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1228
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0944

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_13_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock13.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock13.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock13.extract 32 40).toList = [[800, 288, 576, 960, 960, 0, 0, 768, 0, 0], [800, 288, 96, 992, 992, 0, 0, 768, 0, 0], [800, 288, 96, 992, 928, 0, 0, 768, 0, 0], [800, 288, 96, 992, 960, 0, 0, 768, 0, 0], [800, 288, 96, 928, 960, 0, 0, 768, 0, 0], [800, 288, 96, 960, 960, 0, 0, 768, 0, 0], [1008, 1016, 1016, 0, 896, 384, 640, 0, 0, 0], [1008, 1016, 952, 0, 896, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0104_excludes (r := [800, 288, 576, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_033.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0083_excludes (r := [800, 288, 96, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_035.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0067_excludes (r := [800, 288, 96, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0058_excludes (r := [800, 288, 96, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_038.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_039.excludes order after

theorem typed_original_dispositions_13_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock13.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock13.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock13.extract 40 48).toList = [[1008, 1016, 920, 0, 896, 384, 640, 0, 0, 0], [1008, 1016, 1000, 0, 896, 384, 640, 0, 0, 0], [1008, 1016, 936, 0, 896, 384, 640, 0, 0, 0], [1008, 1016, 424, 0, 896, 384, 640, 0, 0, 0], [1008, 952, 984, 0, 896, 384, 640, 0, 0, 0], [1008, 952, 1000, 0, 896, 384, 640, 0, 0, 0], [1008, 952, 968, 0, 896, 384, 640, 0, 0, 0], [1008, 952, 712, 0, 896, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0020_excludes (r := [1008, 1016, 920, 0, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0024_excludes (r := [1008, 1016, 1000, 0, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_042.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0015_excludes (r := [1008, 1016, 424, 0, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_044.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0019_excludes (r := [1008, 952, 1000, 0, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_046.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo007_excludes (r := [1008, 952, 712, 0, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_13_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock13.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock13.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock13.extract 48 56).toList = [[1008, 920, 1000, 0, 896, 384, 640, 0, 0, 0], [1016, 1016, 1016, 0, 896, 384, 640, 0, 0, 0], [1016, 1016, 944, 0, 896, 384, 640, 0, 0, 0], [1016, 1016, 952, 0, 896, 384, 640, 0, 0, 0], [1016, 1016, 920, 0, 896, 384, 640, 0, 0, 0], [1016, 1016, 992, 0, 896, 384, 640, 0, 0, 0], [1016, 1016, 1000, 0, 896, 384, 640, 0, 0, 0], [1016, 1016, 936, 0, 896, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo007_excludes (r := [1008, 920, 1000, 0, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_049.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_050.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_051.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_052.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0025_excludes (r := [1016, 1016, 992, 0, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_054.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_055.first_cover order) after

theorem typed_original_dispositions_13_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock13.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock13.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock13.extract 56 64).toList = [[1016, 1016, 928, 0, 896, 384, 640, 0, 0, 0], [1016, 1016, 424, 0, 896, 384, 640, 0, 0, 0], [1016, 944, 984, 0, 896, 384, 640, 0, 0, 0], [1016, 944, 1000, 0, 896, 384, 640, 0, 0, 0], [1016, 944, 968, 0, 896, 384, 640, 0, 0, 0], [1016, 944, 712, 0, 896, 384, 640, 0, 0, 0], [1016, 952, 984, 0, 896, 384, 640, 0, 0, 0], [1016, 952, 992, 0, 896, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric013_056.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_057.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0020_excludes (r := [1016, 944, 984, 0, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_059.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_060.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo007_excludes (r := [1016, 944, 712, 0, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original013_062.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0019_excludes (r := [1016, 952, 992, 0, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_13_032
#print axioms typed_original_dispositions_13_040
#print axioms typed_original_dispositions_13_048
#print axioms typed_original_dispositions_13_056
end FiniteTopology.R865TenTargetReplay
