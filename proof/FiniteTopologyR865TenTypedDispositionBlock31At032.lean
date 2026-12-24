module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1632
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1616
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1576
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0372
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1652
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0032
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1680
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1692
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1612
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1528
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1540
public import FiniteTopologyR865OriginalTenGeometricDonors1628
public import FiniteTopologyR865OriginalTenGeometricDonors1448
public import FiniteTopologyR865OriginalTenGeometricDonors1740
public import FiniteTopologyR865OriginalTenGeometricDonors1028
public import FiniteTopologyR865OriginalTenGeometricDonors1736
public import FiniteTopologyR865OriginalTenGeometricDonors1748
public import FiniteTopologyR865OriginalTenGeometricDonors1712
public import FiniteTopologyR865OriginalTenGeometricDonors1636
public import FiniteTopologyR865OriginalTenGeometricDonors0808
public import FiniteTopologyR865OriginalTenGeometricDonors0552
public import FiniteTopologyR865OriginalTenGeometricDonors0648
public import FiniteTopologyR865OriginalTenGeometricDonors0556
public import FiniteTopologyR865OriginalTenGeometricDonors1228
public import FiniteTopologyR865OriginalTenGeometricDonors0396
public import FiniteTopologyR865OriginalTenGeometricDonors0500
public import FiniteTopologyR865OriginalTenGeometricDonors0304
public import FiniteTopologyR865TenSplitMixed031_062Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors0976

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_31_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock31.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock31.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock31.extract 32 40).toList = [[976, 1016, 1016, 320, 768, 960, 0, 768, 0, 0], [976, 1016, 1000, 320, 768, 960, 0, 768, 0, 0], [320, 976, 1008, 1008, 768, 960, 0, 768, 0, 0], [320, 768, 960, 960, 960, 960, 0, 768, 0, 0], [384, 928, 928, 960, 960, 384, 640, 0, 0, 0], [320, 768, 1008, 1008, 960, 960, 0, 768, 0, 0], [1020, 1020, 320, 768, 960, 960, 0, 768, 0, 0], [768, 1016, 1016, 320, 960, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_032.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_033.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_034.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_035.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_036.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_037.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_038.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_039.excludes order after

theorem typed_original_dispositions_31_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock31.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock31.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock31.extract 40 48).toList = [[320, 1016, 1016, 768, 960, 960, 0, 768, 0, 0], [960, 1016, 1016, 320, 768, 960, 0, 768, 0, 0], [768, 960, 1008, 1008, 320, 960, 0, 768, 0, 0], [320, 960, 1008, 1008, 768, 960, 0, 768, 0, 0], [288, 864, 928, 864, 928, 0, 768, 768, 0, 0], [1008, 1008, 1008, 992, 960, 448, 0, 0, 0, 0], [1008, 1008, 992, 992, 960, 448, 0, 0, 0, 0], [1000, 1016, 1016, 928, 992, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_040.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_041.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_042.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_043.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original031_044.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric031_045.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric031_046.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric031_047.first_cover order) after

theorem typed_original_dispositions_31_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock31.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock31.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock31.extract 48 56).toList = [[928, 992, 992, 992, 992, 0, 896, 0, 0, 0], [928, 1016, 1016, 992, 992, 0, 896, 0, 0, 0], [1020, 1020, 928, 992, 992, 0, 896, 0, 0, 0], [992, 1016, 1016, 928, 992, 0, 896, 0, 0, 0], [1020, 1020, 1008, 1008, 0, 0, 0, 0, 0, 0], [1000, 1016, 1016, 0, 992, 0, 0, 0, 0, 0], [984, 1016, 1016, 0, 0, 960, 0, 0, 0, 0], [984, 1016, 1000, 0, 0, 960, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric031_048.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric031_049.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric031_050.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric031_051.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric031_052.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric031_053.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric031_054.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric031_055.first_cover order) after

theorem typed_original_dispositions_31_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock31.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock31.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock31.extract 56 64).toList = [[984, 1000, 1008, 0, 0, 960, 0, 0, 0, 0], [952, 1016, 1016, 0, 0, 0, 896, 0, 0, 0], [952, 1016, 984, 0, 0, 0, 896, 0, 0, 0], [952, 1016, 968, 0, 0, 0, 896, 0, 0, 0], [952, 984, 1000, 0, 0, 0, 896, 0, 0, 0], [952, 984, 992, 0, 0, 0, 896, 0, 0, 0], [888, 1016, 1016, 0, 0, 0, 0, 768, 0, 0], [888, 1016, 952, 0, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric031_056.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric031_057.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric031_058.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric031_059.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric031_060.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric031_061.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed031_062.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric031_063.first_cover order) after

#print axioms typed_original_dispositions_31_032
#print axioms typed_original_dispositions_31_040
#print axioms typed_original_dispositions_31_048
#print axioms typed_original_dispositions_31_056
end FiniteTopology.R865TenTargetReplay
