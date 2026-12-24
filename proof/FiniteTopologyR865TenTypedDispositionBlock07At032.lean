module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstTwoWindow0073
public import FiniteTopologyR865OriginalTenGeometricDonors0092
public import FiniteTopologyR865TenOriginalFirstTwoWindow0046
public import FiniteTopologyR865OriginalTenGeometricDonors1492
public import FiniteTopologyR865OriginalTenGeometricDonors1348
public import FiniteTopologyR865OriginalTenGeometricDonors1432
public import FiniteTopologyR865OriginalTenGeometricDonors1096
public import FiniteTopologyR865OriginalTenGeometricDonors1392
public import FiniteTopologyR865OriginalTenGeometricDonors0760
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0868
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0708
public import FiniteTopologyR865OriginalTenGeometricDonors0600
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0432
public import FiniteTopologyR865OriginalTenGeometricDonors1572
public import FiniteTopologyR865OriginalTenGeometricDonors1532
public import FiniteTopologyR865OriginalTenGeometricDonors0688
public import FiniteTopologyR865OriginalTenGeometricDonors0740
public import FiniteTopologyR865OriginalTenGeometricDonors1212
public import FiniteTopologyR865OriginalTenGeometricDonors1316
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0100
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0072
public import FiniteTopologyR865TenOriginalFirstTwoWindow0040
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1428
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1332
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0828
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0888
public import FiniteTopologyR865OriginalTenGeometricDonors0992
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors007_062

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_07_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock07.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock07.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock07.extract 32 40).toList = [[800, 352, 288, 992, 928, 0, 0, 768, 0, 0], [800, 352, 288, 992, 960, 0, 0, 768, 0, 0], [800, 352, 288, 928, 960, 0, 0, 768, 0, 0], [800, 352, 288, 960, 960, 0, 0, 768, 0, 0], [1016, 1016, 992, 448, 704, 192, 0, 0, 0, 0], [1016, 984, 992, 448, 704, 192, 0, 0, 0, 0], [1016, 1000, 1008, 448, 704, 192, 0, 0, 0, 0], [1016, 1000, 976, 448, 704, 192, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0073_excludes (r := [800, 352, 288, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_033.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0046_excludes (r := [800, 352, 288, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0046_excludes (r := [800, 352, 288, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_036.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_037.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_038.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_039.first_cover order) after

theorem typed_original_dispositions_07_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock07.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock07.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock07.extract 40 48).toList = [[984, 1000, 1008, 448, 704, 192, 0, 0, 0, 0], [192, 1008, 976, 992, 448, 704, 0, 0, 0, 0], [400, 992, 992, 976, 0, 896, 384, 0, 0, 0], [400, 992, 1008, 976, 0, 896, 384, 0, 0, 0], [400, 992, 1008, 960, 0, 896, 384, 0, 0, 0], [400, 992, 944, 976, 0, 896, 384, 0, 0, 0], [400, 992, 944, 960, 0, 896, 384, 0, 0, 0], [400, 1008, 1008, 976, 0, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_040.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_041.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_042.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_043.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_044.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_045.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_046.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_047.first_cover order) after

theorem typed_original_dispositions_07_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock07.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock07.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock07.extract 48 56).toList = [[400, 1008, 1008, 960, 0, 896, 384, 0, 0, 0], [400, 1008, 944, 976, 0, 896, 384, 0, 0, 0], [400, 1008, 944, 960, 0, 896, 384, 0, 0, 0], [800, 832, 992, 992, 992, 0, 0, 768, 0, 0], [800, 832, 992, 992, 928, 0, 0, 768, 0, 0], [800, 832, 992, 928, 928, 0, 0, 768, 0, 0], [800, 832, 992, 928, 960, 0, 0, 768, 0, 0], [800, 832, 928, 960, 928, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_048.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_049.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_050.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_051.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_052.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_053.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_054.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_055.excludes order after

theorem typed_original_dispositions_07_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock07.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock07.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock07.extract 56 64).toList = [[1020, 1020, 448, 704, 832, 448, 0, 0, 0, 0], [448, 1016, 1016, 448, 704, 832, 0, 0, 0, 0], [832, 1016, 1016, 448, 704, 448, 0, 0, 0, 0], [832, 448, 1008, 1008, 448, 704, 0, 0, 0, 0], [400, 656, 992, 992, 0, 896, 896, 0, 0, 0], [400, 656, 992, 1008, 0, 896, 896, 0, 0, 0], [400, 656, 1008, 1008, 0, 896, 896, 0, 0, 0], [416, 672, 896, 992, 992, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0040_excludes (r := [1020, 1020, 448, 704, 832, 448, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_057.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_058.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_059.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original007_060.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_061.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst007_062.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric007_063.first_cover order) after

#print axioms typed_original_dispositions_07_032
#print axioms typed_original_dispositions_07_040
#print axioms typed_original_dispositions_07_048
#print axioms typed_original_dispositions_07_056
end FiniteTopology.R865TenTargetReplay
