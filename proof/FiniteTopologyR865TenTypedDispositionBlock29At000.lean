module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors1284
public import FiniteTopologyR865OriginalTenGeometricDonors1196
public import FiniteTopologyR865OriginalTenGeometricDonors0800
public import FiniteTopologyR865OriginalTenGeometricDonors0336
public import FiniteTopologyR865OriginalTenGeometricDonors0720
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0268
public import FiniteTopologyR865TenSplitMixed029_007Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors1464
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0320
public import FiniteTopologyR865OriginalTenGeometricDonors0968
public import FiniteTopologyR865OriginalTenGeometricDonors0192
public import FiniteTopologyR865TenOriginalFirstTwoWindow0116
public import FiniteTopologyR865OriginalTenGeometricDonors1668
public import FiniteTopologyR865OriginalTenGeometricDonors0496
public import FiniteTopologyR865OriginalTenGeometricDonors0552
public import FiniteTopologyR865OriginalTenGeometricDonors1408
public import FiniteTopologyR865OriginalTenGeometricDonors1628
public import FiniteTopologyR865OriginalTenGeometricDonors1544
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors029_031

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_29_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock29.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock29.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock29.extract 0 8).toList = [[904, 1008, 1016, 0, 896, 384, 384, 0, 0, 0], [904, 1016, 1016, 0, 896, 384, 384, 0, 0, 0], [912, 384, 992, 1008, 0, 896, 384, 0, 0, 0], [912, 384, 1008, 1008, 0, 896, 384, 0, 0, 0], [928, 384, 384, 992, 992, 0, 896, 0, 0, 0], [816, 784, 960, 1008, 0, 0, 768, 768, 0, 0], [816, 784, 960, 992, 0, 0, 768, 768, 0, 0], [816, 784, 1008, 1008, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_000.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_001.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_002.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_003.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_004.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_005.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_006.excludes order after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed029_007.verified_original_disposition

theorem typed_original_dispositions_29_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock29.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock29.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock29.extract 8 16).toList = [[816, 784, 1008, 976, 0, 0, 768, 768, 0, 0], [816, 784, 1008, 992, 0, 0, 768, 768, 0, 0], [816, 784, 976, 992, 0, 0, 768, 768, 0, 0], [816, 784, 992, 992, 0, 0, 768, 768, 0, 0], [864, 800, 768, 992, 992, 0, 0, 768, 0, 0], [864, 800, 768, 992, 928, 0, 0, 768, 0, 0], [864, 800, 768, 992, 960, 0, 0, 768, 0, 0], [864, 800, 768, 928, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_008.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_009.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_010.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original029_011.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_012.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_013.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_014.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0116_excludes (r := [864, 800, 768, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_29_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock29.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock29.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock29.extract 16 24).toList = [[864, 800, 768, 960, 960, 0, 0, 768, 0, 0], [904, 1008, 1016, 0, 896, 384, 640, 0, 0, 0], [904, 1016, 1016, 0, 896, 384, 640, 0, 0, 0], [912, 640, 992, 1008, 0, 896, 384, 0, 0, 0], [912, 640, 1008, 1008, 0, 896, 384, 0, 0, 0], [928, 384, 640, 992, 992, 0, 896, 0, 0, 0], [912, 896, 992, 1008, 0, 384, 640, 0, 0, 0], [912, 896, 1008, 1008, 0, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0116_excludes (r := [864, 800, 768, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_017.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_018.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_019.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_020.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_021.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_022.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_023.first_cover order) after

theorem typed_original_dispositions_29_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock29.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock29.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock29.extract 24 32).toList = [[864, 800, 288, 992, 992, 0, 0, 768, 0, 0], [864, 800, 288, 992, 928, 0, 0, 768, 0, 0], [864, 800, 288, 992, 960, 0, 0, 768, 0, 0], [864, 800, 288, 928, 960, 0, 0, 768, 0, 0], [864, 800, 288, 960, 960, 0, 0, 768, 0, 0], [1016, 1016, 1008, 960, 448, 192, 0, 0, 0, 0], [1016, 1016, 976, 960, 448, 192, 0, 0, 0, 0], [1016, 1016, 992, 960, 448, 192, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_024.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_025.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_026.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0116_excludes (r := [864, 800, 288, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0116_excludes (r := [864, 800, 288, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_029.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric029_030.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst029_031.first_cover_on_original order) after

#print axioms typed_original_dispositions_29_000
#print axioms typed_original_dispositions_29_008
#print axioms typed_original_dispositions_29_016
#print axioms typed_original_dispositions_29_024
end FiniteTopology.R865TenTargetReplay
