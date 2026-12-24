module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors1748
public import FiniteTopologyR865OriginalTenGeometricDonors1720
public import FiniteTopologyR865OriginalTenGeometricDonors0848
public import FiniteTopologyR865OriginalTenImmediateOrdTwo002
public import FiniteTopologyR865TenOriginalFirstTwoWindow0005
public import FiniteTopologyR865OriginalTenImmediateOrdTwo003
public import FiniteTopologyR865OriginalTenGeometricDonors0512
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0160
public import FiniteTopologyR865OriginalTenGeometricDonors0128
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0032
public import FiniteTopologyR865OriginalTenGeometricDonors1304
public import FiniteTopologyR865OriginalTenGeometricDonors1156
public import FiniteTopologyR865OriginalTenGeometricDonors0408
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0276
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0220
public import FiniteTopologyR865OriginalTenGeometricDonors0016
public import FiniteTopologyR865TenOriginalFirstTwoWindow0097
public import FiniteTopologyR865TenOriginalFirstTwoWindow0070
public import FiniteTopologyR865OriginalTenGeometricDonors1260
public import FiniteTopologyR865OriginalTenGeometricDonors1060
public import FiniteTopologyR865OriginalTenGeometricDonors1240
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0696
public import FiniteTopologyR865OriginalTenGeometricDonors0852

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_05_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock05.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock05.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock05.extract 32 40).toList = [[1020, 1020, 896, 992, 992, 0, 896, 0, 0, 0], [992, 1016, 1016, 896, 992, 0, 896, 0, 0, 0], [944, 976, 944, 976, 0, 896, 896, 0, 0, 0], [24, 992, 1016, 0, 0, 768, 768, 768, 0, 0], [24, 1016, 1016, 0, 0, 768, 768, 768, 0, 0], [24, 1016, 1000, 0, 0, 768, 768, 768, 0, 0], [24, 1000, 1008, 0, 0, 768, 768, 768, 0, 0], [48, 768, 960, 1008, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_032.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_033.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_034.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo002_excludes (r := [24, 992, 1016, 0, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_036.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0005_excludes (r := [24, 1016, 1000, 0, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo002_excludes (r := [24, 1000, 1008, 0, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo003_excludes (r := [48, 768, 960, 1008, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_05_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock05.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock05.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock05.extract 40 48).toList = [[48, 768, 1008, 1008, 0, 0, 768, 768, 0, 0], [48, 768, 1008, 976, 0, 0, 768, 768, 0, 0], [48, 768, 976, 992, 0, 0, 768, 768, 0, 0], [96, 768, 768, 992, 992, 0, 0, 768, 0, 0], [96, 768, 768, 992, 928, 0, 0, 768, 0, 0], [96, 768, 768, 928, 960, 0, 0, 768, 0, 0], [1020, 1020, 192, 768, 192, 768, 0, 0, 0, 0], [768, 1016, 1016, 192, 768, 192, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_040.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_041.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo003_excludes (r := [48, 768, 976, 992, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_043.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_044.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo003_excludes (r := [96, 768, 768, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_046.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_047.first_cover order) after

theorem typed_original_dispositions_05_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock05.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock05.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock05.extract 48 56).toList = [[192, 768, 1008, 1008, 192, 768, 0, 0, 0, 0], [48, 48, 960, 1008, 0, 0, 768, 768, 0, 0], [48, 48, 960, 976, 0, 0, 768, 768, 0, 0], [48, 48, 1008, 1008, 0, 0, 768, 768, 0, 0], [48, 48, 1008, 976, 0, 0, 768, 768, 0, 0], [48, 48, 976, 976, 0, 0, 768, 768, 0, 0], [48, 48, 976, 992, 0, 0, 768, 768, 0, 0], [96, 768, 96, 992, 992, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_048.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo003_excludes (r := [48, 48, 960, 1008, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo003_excludes (r := [48, 48, 960, 976, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_051.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_052.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_053.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo003_excludes (r := [48, 48, 976, 992, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_055.first_cover order) after

theorem typed_original_dispositions_05_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock05.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock05.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock05.extract 56 64).toList = [[96, 768, 96, 992, 928, 0, 0, 768, 0, 0], [96, 768, 96, 928, 928, 0, 0, 768, 0, 0], [96, 768, 96, 928, 960, 0, 0, 768, 0, 0], [1016, 1016, 1000, 192, 768, 192, 0, 0, 0, 0], [1016, 1016, 968, 192, 768, 192, 0, 0, 0, 0], [1016, 984, 1000, 192, 768, 192, 0, 0, 0, 0], [1016, 984, 992, 192, 768, 192, 0, 0, 0, 0], [1016, 1000, 976, 192, 768, 192, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0097_excludes (r := [96, 768, 96, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0070_excludes (r := [96, 768, 96, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo003_excludes (r := [96, 768, 96, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_059.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_060.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_061.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_062.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_063.first_cover order) after

#print axioms typed_original_dispositions_05_032
#print axioms typed_original_dispositions_05_040
#print axioms typed_original_dispositions_05_048
#print axioms typed_original_dispositions_05_056
end FiniteTopology.R865TenTargetReplay
