module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1048
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0916
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0936
public import FiniteTopologyR865TenOriginalFirstTwoWindow0011
public import FiniteTopologyR865TenOriginalFirstTwoWindow0009
public import FiniteTopologyR865OriginalTenImmediateOrdTwo001
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0988
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0820
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0664
public import FiniteTopologyR865OriginalTenImmediateOrdTwo002
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0788
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0524
public import FiniteTopologyR865OriginalTenGeometricDonors0840
public import FiniteTopologyR865OriginalTenGeometricDonors0596
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0192
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0568
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0468
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0596
public import FiniteTopologyR865OriginalTenGeometricDonors0752
public import FiniteTopologyR865OriginalTenGeometricDonors0508
public import FiniteTopologyR865OriginalTenGeometricDonors0664
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0296
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0132
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0056
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0032
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0168

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_01_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock01.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock01.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock01.extract 32 40).toList = [[1016, 1016, 920, 0, 384, 640, 768, 0, 0, 0], [1016, 1016, 912, 0, 384, 640, 768, 0, 0, 0], [1016, 1016, 408, 0, 384, 640, 768, 0, 0, 0], [1016, 944, 984, 0, 384, 640, 768, 0, 0, 0], [1016, 944, 968, 0, 384, 640, 768, 0, 0, 0], [1016, 944, 840, 0, 384, 640, 768, 0, 0, 0], [1016, 952, 984, 0, 384, 640, 768, 0, 0, 0], [1016, 952, 968, 0, 384, 640, 768, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_032.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_033.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_034.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0011_excludes (r := [1016, 944, 984, 0, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0009_excludes (r := [1016, 944, 968, 0, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo001_excludes (r := [1016, 944, 840, 0, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_038.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_039.excludes order after

theorem typed_original_dispositions_01_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock01.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock01.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock01.extract 40 48).toList = [[1016, 952, 960, 0, 384, 640, 768, 0, 0, 0], [1016, 952, 840, 0, 384, 640, 768, 0, 0, 0], [768, 992, 1008, 1008, 0, 384, 640, 0, 0, 0], [768, 992, 1008, 944, 0, 384, 640, 0, 0, 0], [768, 992, 1008, 432, 0, 384, 640, 0, 0, 0], [944, 984, 1000, 0, 384, 640, 768, 0, 0, 0], [768, 992, 944, 976, 0, 384, 640, 0, 0, 0], [768, 992, 944, 720, 0, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_040.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo002_excludes (r := [1016, 952, 840, 0, 384, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_042.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_043.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo002_excludes (r := [768, 992, 1008, 432, 0, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric001_045.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric001_046.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_047.excludes order after

theorem typed_original_dispositions_01_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock01.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock01.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock01.extract 48 56).toList = [[768, 992, 432, 720, 0, 384, 640, 0, 0, 0], [768, 1008, 1008, 1008, 0, 384, 640, 0, 0, 0], [768, 1008, 1008, 944, 0, 384, 640, 0, 0, 0], [768, 1008, 1008, 928, 0, 384, 640, 0, 0, 0], [768, 1008, 1008, 432, 0, 384, 640, 0, 0, 0], [952, 984, 1000, 0, 384, 640, 768, 0, 0, 0], [768, 1008, 944, 976, 0, 384, 640, 0, 0, 0], [768, 1008, 944, 960, 0, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo002_excludes (r := [768, 992, 432, 720, 0, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_049.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_050.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_051.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_052.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric001_053.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric001_054.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric001_055.first_cover order) after

theorem typed_original_dispositions_01_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock01.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock01.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock01.extract 56 64).toList = [[768, 1008, 944, 720, 0, 384, 640, 0, 0, 0], [768, 1008, 928, 720, 0, 384, 640, 0, 0, 0], [768, 1008, 432, 720, 0, 384, 640, 0, 0, 0], [288, 544, 992, 992, 992, 0, 0, 768, 0, 0], [288, 544, 992, 992, 928, 0, 0, 768, 0, 0], [288, 544, 992, 992, 960, 0, 0, 768, 0, 0], [288, 544, 992, 928, 960, 0, 0, 768, 0, 0], [288, 544, 992, 960, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_056.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_057.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_058.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_059.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_060.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_061.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo002_excludes (r := [288, 544, 992, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo002_excludes (r := [288, 544, 992, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_01_032
#print axioms typed_original_dispositions_01_040
#print axioms typed_original_dispositions_01_048
#print axioms typed_original_dispositions_01_056
end FiniteTopology.R865TenTargetReplay
