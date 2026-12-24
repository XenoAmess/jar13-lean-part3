module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors1624
public import FiniteTopologyR865OriginalTenGeometricDonors1696
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors032_037
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors026_003
public import FiniteTopologyR865OriginalTenGeometricDonors1736
public import FiniteTopologyR865OriginalTenGeometricDonors1664
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors026_006
public import FiniteTopologyR865TenSplitMixed026_007Terminal
public import FiniteTopologyR865TenSplitMixed026_008Terminal
public import FiniteTopologyR865TenSplitMixed026_009Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors1704
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors004_021
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors002_082
public import FiniteTopologyR865TenSplitMixed026_016Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors1672
public import FiniteTopologyR865OriginalTenGeometricDonors1564
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors025_025
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors016_116
public import FiniteTopologyR865OriginalTenGeometricDonors1444
public import FiniteTopologyR865OriginalTenGeometricDonors1192
public import FiniteTopologyR865OriginalTenGeometricDonors1020
public import FiniteTopologyR865OriginalTenGeometricDonors0796
public import FiniteTopologyR865OriginalTenGeometricDonors1540
public import FiniteTopologyR865TenSplitMixed026_026Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors1220
public import FiniteTopologyR865TenSplitMixed026_028Terminal
public import FiniteTopologyR865TenSplitMixed026_029Terminal
public import FiniteTopologyR865TenSplitMixed026_030Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors0952

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_26_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock26.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock26.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock26.extract 0 8).toList = [[984, 1000, 1008, 960, 960, 960, 0, 0, 0, 0], [1020, 1020, 960, 960, 448, 448, 0, 0, 0, 0], [448, 1016, 1016, 960, 960, 448, 0, 0, 0, 0], [448, 448, 1008, 1008, 960, 960, 0, 0, 0, 0], [960, 1016, 1016, 960, 448, 448, 0, 0, 0, 0], [960, 448, 1008, 1008, 960, 448, 0, 0, 0, 0], [912, 912, 992, 992, 0, 896, 896, 0, 0, 0], [912, 912, 992, 1008, 0, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_000.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_001.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst026_002.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst026_003.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_004.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_005.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst026_006.first_cover_on_original order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed026_007.verified_original_disposition

theorem typed_original_dispositions_26_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock26.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock26.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock26.extract 8 16).toList = [[912, 912, 1008, 1008, 0, 896, 896, 0, 0, 0], [928, 928, 896, 992, 992, 0, 896, 0, 0, 0], [1020, 1020, 960, 960, 448, 704, 0, 0, 0, 0], [704, 1016, 1016, 960, 960, 448, 0, 0, 0, 0], [448, 704, 1008, 1008, 960, 960, 0, 0, 0, 0], [960, 1016, 1016, 960, 448, 704, 0, 0, 0, 0], [960, 704, 1008, 1008, 960, 448, 0, 0, 0, 0], [960, 960, 1008, 1008, 448, 704, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed026_008.verified_original_disposition
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed026_009.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_010.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst026_011.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst026_012.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst026_013.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_014.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst026_015.first_cover_on_original order) after

theorem typed_original_dispositions_26_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock26.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock26.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock26.extract 16 24).toList = [[928, 928, 416, 992, 992, 0, 896, 0, 0, 0], [1020, 1020, 960, 960, 448, 192, 0, 0, 0, 0], [192, 1016, 1016, 960, 960, 448, 0, 0, 0, 0], [448, 1016, 1016, 960, 960, 192, 0, 0, 0, 0], [448, 192, 1008, 1008, 960, 960, 0, 0, 0, 0], [960, 1016, 1016, 960, 448, 192, 0, 0, 0, 0], [960, 192, 1008, 1008, 960, 448, 0, 0, 0, 0], [960, 448, 1008, 1008, 960, 192, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed026_016.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_017.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_018.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst026_019.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst026_020.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_021.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_022.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_023.first_cover order) after

theorem typed_original_dispositions_26_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock26.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock26.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock26.extract 24 32).toList = [[912, 912, 992, 992, 0, 896, 384, 0, 0, 0], [912, 912, 992, 1008, 0, 896, 384, 0, 0, 0], [912, 912, 1008, 1008, 0, 896, 384, 0, 0, 0], [928, 928, 384, 992, 992, 0, 896, 0, 0, 0], [864, 864, 800, 992, 992, 0, 0, 768, 0, 0], [864, 864, 800, 992, 928, 0, 0, 768, 0, 0], [864, 864, 800, 992, 960, 0, 0, 768, 0, 0], [864, 864, 800, 928, 928, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_024.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_025.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed026_026.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_027.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed026_028.verified_original_disposition
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed026_029.verified_original_disposition
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed026_030.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_031.first_cover order) after

#print axioms typed_original_dispositions_26_000
#print axioms typed_original_dispositions_26_008
#print axioms typed_original_dispositions_26_016
#print axioms typed_original_dispositions_26_024
end FiniteTopology.R865TenTargetReplay
