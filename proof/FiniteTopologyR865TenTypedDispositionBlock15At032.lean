module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0992
public import FiniteTopologyR865OriginalTenImmediateOrdTwo009
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0684
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1108
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0836
public import FiniteTopologyR865OriginalTenGeometricDonors1008
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0660
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1124
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0928
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0716
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1056
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0576
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0288
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0752
public import FiniteTopologyR865OriginalTenGeometricDonors0672
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0608
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0416
public import FiniteTopologyR865OriginalTenGeometricDonors0576
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0516
public import FiniteTopologyR865OriginalTenGeometricDonors0440
public import FiniteTopologyR865OriginalTenGeometricDonors0528
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0364
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0396

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_15_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock15.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock15.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock15.extract 32 40).toList = [[1016, 968, 1008, 448, 192, 768, 0, 0, 0, 0], [528, 992, 992, 1008, 0, 896, 384, 0, 0, 0], [528, 992, 992, 944, 0, 896, 384, 0, 0, 0], [528, 992, 992, 976, 0, 896, 384, 0, 0, 0], [528, 992, 992, 464, 0, 896, 384, 0, 0, 0], [528, 992, 1008, 1008, 0, 896, 384, 0, 0, 0], [528, 992, 1008, 944, 0, 896, 384, 0, 0, 0], [528, 992, 1008, 976, 0, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_032.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo009_excludes (r := [528, 992, 992, 1008, 0, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo009_excludes (r := [528, 992, 992, 944, 0, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_035.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo009_excludes (r := [528, 992, 992, 464, 0, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_037.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_038.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric015_039.first_cover order) after

theorem typed_original_dispositions_15_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock15.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock15.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock15.extract 40 48).toList = [[528, 992, 1008, 960, 0, 896, 384, 0, 0, 0], [528, 992, 1008, 464, 0, 896, 384, 0, 0, 0], [528, 992, 944, 976, 0, 896, 384, 0, 0, 0], [528, 992, 944, 960, 0, 896, 384, 0, 0, 0], [528, 992, 944, 464, 0, 896, 384, 0, 0, 0], [528, 1008, 1008, 1008, 0, 896, 384, 0, 0, 0], [528, 1008, 1008, 944, 0, 896, 384, 0, 0, 0], [528, 1008, 1008, 976, 0, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_040.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_041.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_042.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo009_excludes (r := [528, 992, 944, 960, 0, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo009_excludes (r := [528, 992, 944, 464, 0, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_045.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_046.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric015_047.first_cover order) after

theorem typed_original_dispositions_15_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock15.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock15.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock15.extract 48 56).toList = [[528, 1008, 1008, 960, 0, 896, 384, 0, 0, 0], [528, 1008, 1008, 464, 0, 896, 384, 0, 0, 0], [984, 1000, 1008, 448, 192, 768, 0, 0, 0, 0], [528, 1008, 944, 976, 0, 896, 384, 0, 0, 0], [528, 1008, 944, 960, 0, 896, 384, 0, 0, 0], [528, 1008, 944, 464, 0, 896, 384, 0, 0, 0], [192, 1008, 1008, 976, 448, 768, 0, 0, 0, 0], [192, 1008, 976, 992, 448, 768, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric015_048.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_049.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_050.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_051.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_052.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo009_excludes (r := [528, 1008, 944, 464, 0, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_054.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric015_055.first_cover order) after

theorem typed_original_dispositions_15_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock15.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock15.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock15.extract 56 64).toList = [[192, 1008, 976, 864, 448, 768, 0, 0, 0, 0], [384, 544, 992, 992, 992, 0, 896, 0, 0, 0], [448, 1008, 1008, 976, 192, 768, 0, 0, 0, 0], [448, 1008, 1008, 720, 192, 768, 0, 0, 0, 0], [448, 1008, 976, 992, 192, 768, 0, 0, 0, 0], [448, 1008, 976, 864, 192, 768, 0, 0, 0, 0], [448, 1008, 720, 992, 192, 768, 0, 0, 0, 0], [448, 1008, 720, 864, 192, 768, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_056.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_057.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric015_058.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_059.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric015_060.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric015_061.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_062.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original015_063.excludes order after

#print axioms typed_original_dispositions_15_032
#print axioms typed_original_dispositions_15_040
#print axioms typed_original_dispositions_15_048
#print axioms typed_original_dispositions_15_056
end FiniteTopology.R865TenTargetReplay
