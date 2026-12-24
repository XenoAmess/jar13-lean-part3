module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors0952
public import FiniteTopologyR865OriginalTenGeometricDonors0956
public import FiniteTopologyR865OriginalTenGeometricDonors1676
public import FiniteTopologyR865OriginalTenGeometricDonors1588
public import FiniteTopologyR865OriginalTenGeometricDonors1512
public import FiniteTopologyR865OriginalTenGeometricDonors1404
public import FiniteTopologyR865OriginalTenGeometricDonors1480
public import FiniteTopologyR865OriginalTenGeometricDonors1192
public import FiniteTopologyR865OriginalTenGeometricDonors1024
public import FiniteTopologyR865OriginalTenGeometricDonors1500
public import FiniteTopologyR865OriginalTenGeometricDonors1220
public import FiniteTopologyR865TenSplitMixed026_043Terminal
public import FiniteTopologyR865TenSplitMixed026_044Terminal
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors026_047
public import FiniteTopologyR865OriginalTenGeometricDonors1708
public import FiniteTopologyR865OriginalTenGeometricDonors1684
public import FiniteTopologyR865OriginalTenGeometricDonors1624
public import FiniteTopologyR865OriginalTenGeometricDonors1604
public import FiniteTopologyR865TenOriginalFirstTwoWindow0065
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors017_014
public import FiniteTopologyR865TenOriginalFirstTwoWindow0036
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors025_025
public import FiniteTopologyR865OriginalTenGeometricDonors1716
public import FiniteTopologyR865OriginalTenGeometricDonors1460
public import FiniteTopologyR865OriginalTenGeometricDonors1636
public import FiniteTopologyR865OriginalTenGeometricDonors1540
public import FiniteTopologyR865OriginalTenGeometricDonors1364
public import FiniteTopologyR865OriginalTenGeometricDonors1136

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_26_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock26.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock26.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock26.extract 32 40).toList = [[864, 864, 800, 928, 960, 0, 0, 768, 0, 0], [864, 864, 800, 960, 960, 0, 0, 768, 0, 0], [1020, 1020, 960, 960, 448, 576, 0, 0, 0, 0], [576, 1016, 1016, 960, 960, 448, 0, 0, 0, 0], [448, 1016, 1016, 960, 960, 576, 0, 0, 0, 0], [448, 576, 1008, 1008, 960, 960, 0, 0, 0, 0], [960, 1016, 1016, 960, 448, 576, 0, 0, 0, 0], [960, 576, 1008, 1008, 960, 448, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_032.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_033.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_034.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_035.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_036.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_037.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_038.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_039.first_cover order) after

theorem typed_original_dispositions_26_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock26.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock26.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock26.extract 40 48).toList = [[960, 448, 1008, 1008, 960, 576, 0, 0, 0, 0], [960, 960, 1008, 1008, 448, 576, 0, 0, 0, 0], [928, 928, 160, 992, 992, 0, 896, 0, 0, 0], [864, 864, 352, 992, 992, 0, 0, 768, 0, 0], [864, 864, 352, 992, 928, 0, 0, 768, 0, 0], [864, 864, 352, 928, 928, 0, 0, 768, 0, 0], [864, 864, 352, 928, 960, 0, 0, 768, 0, 0], [1016, 1016, 1016, 960, 960, 448, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_040.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_041.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_042.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed026_043.verified_original_disposition
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed026_044.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_045.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_046.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst026_047.first_cover_on_original order) after

theorem typed_original_dispositions_26_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock26.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock26.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock26.extract 48 56).toList = [[1016, 1016, 984, 960, 960, 448, 0, 0, 0, 0], [1016, 1016, 1000, 960, 960, 448, 0, 0, 0, 0], [1016, 1016, 992, 960, 960, 448, 0, 0, 0, 0], [1016, 984, 1000, 960, 960, 448, 0, 0, 0, 0], [1016, 984, 992, 960, 960, 448, 0, 0, 0, 0], [1016, 1000, 1008, 960, 960, 448, 0, 0, 0, 0], [448, 1008, 1008, 1008, 960, 960, 0, 0, 0, 0], [984, 1000, 1008, 960, 960, 448, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_048.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_049.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_050.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_051.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_052.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0065_excludes (r := [1016, 1000, 1008, 960, 960, 448, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst026_054.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0036_excludes (r := [984, 1000, 1008, 960, 960, 448, 0, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_26_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock26.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock26.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock26.extract 56 64).toList = [[960, 1008, 1008, 1008, 960, 448, 0, 0, 0, 0], [960, 1008, 1008, 992, 960, 448, 0, 0, 0, 0], [928, 928, 992, 992, 992, 0, 896, 0, 0, 0], [1020, 1020, 960, 960, 192, 192, 0, 0, 0, 0], [192, 1016, 1016, 960, 960, 192, 0, 0, 0, 0], [192, 192, 1008, 1008, 960, 960, 0, 0, 0, 0], [960, 1016, 1016, 960, 192, 192, 0, 0, 0, 0], [960, 192, 1008, 1008, 960, 192, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst026_056.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_057.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_058.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_059.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_060.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_061.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_062.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric026_063.first_cover order) after

#print axioms typed_original_dispositions_26_032
#print axioms typed_original_dispositions_26_040
#print axioms typed_original_dispositions_26_048
#print axioms typed_original_dispositions_26_056
end FiniteTopology.R865TenTargetReplay
