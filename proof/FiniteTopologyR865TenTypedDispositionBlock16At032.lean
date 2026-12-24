module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0344
public import FiniteTopologyR865OriginalTenGeometricDonors1420
public import FiniteTopologyR865OriginalTenGeometricDonors1176
public import FiniteTopologyR865OriginalTenGeometricDonors1008
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1028
public import FiniteTopologyR865OriginalTenGeometricDonors1400
public import FiniteTopologyR865OriginalTenGeometricDonors1356
public import FiniteTopologyR865OriginalTenGeometricDonors1116
public import FiniteTopologyR865OriginalTenGeometricDonors1180
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0948
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0952
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0752
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0904
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0840
public import FiniteTopologyR865OriginalTenImmediateOrdTwo009
public import FiniteTopologyR865OriginalTenGeometricDonors1704
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1564
public import FiniteTopologyR865OriginalTenGeometricDonors1716
public import FiniteTopologyR865OriginalTenGeometricDonors1268
public import FiniteTopologyR865OriginalTenGeometricDonors1664
public import FiniteTopologyR865OriginalTenGeometricDonors1184
public import FiniteTopologyR865OriginalTenGeometricDonors1272
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0996

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_16_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock16.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock16.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock16.extract 32 40).toList = [[800, 864, 928, 864, 928, 0, 768, 768, 0, 0], [992, 992, 1008, 976, 0, 896, 384, 0, 0, 0], [992, 992, 944, 976, 0, 896, 384, 0, 0, 0], [992, 992, 976, 976, 0, 896, 384, 0, 0, 0], [992, 992, 976, 464, 0, 896, 384, 0, 0, 0], [992, 1008, 1008, 976, 0, 896, 384, 0, 0, 0], [992, 1008, 1008, 960, 0, 896, 384, 0, 0, 0], [992, 1008, 944, 976, 0, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_032.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_033.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_034.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_035.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_036.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_037.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_038.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_039.first_cover order) after

theorem typed_original_dispositions_16_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock16.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock16.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock16.extract 40 48).toList = [[992, 1008, 944, 960, 0, 896, 384, 0, 0, 0], [992, 1008, 976, 976, 0, 896, 384, 0, 0, 0], [992, 1008, 976, 960, 0, 896, 384, 0, 0, 0], [992, 1008, 976, 464, 0, 896, 384, 0, 0, 0], [992, 1008, 960, 464, 0, 896, 384, 0, 0, 0], [992, 944, 944, 976, 0, 896, 384, 0, 0, 0], [992, 944, 944, 960, 0, 896, 384, 0, 0, 0], [992, 944, 976, 976, 0, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_040.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_041.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_042.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_043.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_044.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_045.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_046.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_047.excludes order after

theorem typed_original_dispositions_16_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock16.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock16.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock16.extract 48 56).toList = [[992, 944, 976, 960, 0, 896, 384, 0, 0, 0], [992, 944, 976, 464, 0, 896, 384, 0, 0, 0], [992, 944, 960, 464, 0, 896, 384, 0, 0, 0], [976, 1016, 1016, 0, 832, 960, 0, 768, 0, 0], [976, 1016, 1000, 0, 832, 960, 0, 768, 0, 0], [1008, 1008, 1008, 976, 0, 896, 384, 0, 0, 0], [1008, 1008, 1008, 960, 0, 896, 384, 0, 0, 0], [1008, 1008, 944, 976, 0, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_048.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_049.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo009_excludes (r := [992, 944, 960, 464, 0, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_051.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_052.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_053.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_054.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_055.first_cover order) after

theorem typed_original_dispositions_16_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock16.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock16.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock16.extract 56 64).toList = [[1008, 1008, 944, 960, 0, 896, 384, 0, 0, 0], [1008, 1008, 976, 976, 0, 896, 384, 0, 0, 0], [1008, 1008, 976, 960, 0, 896, 384, 0, 0, 0], [1008, 1008, 976, 464, 0, 896, 384, 0, 0, 0], [1008, 1008, 960, 960, 0, 896, 384, 0, 0, 0], [1008, 1008, 960, 464, 0, 896, 384, 0, 0, 0], [1008, 944, 944, 976, 0, 896, 384, 0, 0, 0], [1008, 944, 944, 960, 0, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_056.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_057.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_058.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_059.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_060.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric016_061.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_062.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original016_063.excludes order after

#print axioms typed_original_dispositions_16_032
#print axioms typed_original_dispositions_16_040
#print axioms typed_original_dispositions_16_048
#print axioms typed_original_dispositions_16_056
end FiniteTopology.R865TenTargetReplay
