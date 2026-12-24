module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors0456
public import FiniteTopologyR865OriginalTenGeometricDonors0288
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0548
public import FiniteTopologyR865OriginalTenGeometricDonors0880
public import FiniteTopologyR865OriginalTenGeometricDonors0920
public import FiniteTopologyR865TenOriginalFirstTwoWindow0004
public import FiniteTopologyR865OriginalTenGeometricDonors1164
public import FiniteTopologyR865OriginalTenGeometricDonors1168
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0184
public import FiniteTopologyR865OriginalTenGeometricDonors1444
public import FiniteTopologyR865OriginalTenGeometricDonors1192
public import FiniteTopologyR865TenOriginalFirstTwoWindow0009
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors023_044
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors003_094
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors016_116
public import FiniteTopologyR865OriginalTenGeometricDonors1476
public import FiniteTopologyR865OriginalTenGeometricDonors1280
public import FiniteTopologyR865OriginalTenGeometricDonors1132
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0908
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0780
public import FiniteTopologyR865OriginalTenImmediateOrdTwo016
public import FiniteTopologyR865OriginalTenGeometricDonors1364
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0852
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors029_031
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors023_058
public import FiniteTopologyR865OriginalTenGeometricDonors0676
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors010_034
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors011_002
public import FiniteTopologyR865OriginalTenGeometricDonors0376

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_23_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock23.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock23.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock23.extract 32 40).toList = [[896, 144, 1008, 1008, 0, 0, 896, 0, 0, 0], [896, 144, 1008, 992, 0, 0, 896, 0, 0, 0], [24, 992, 1016, 0, 0, 896, 896, 0, 0, 0], [24, 1016, 1016, 0, 0, 896, 896, 0, 0, 0], [24, 1016, 1000, 0, 0, 896, 896, 0, 0, 0], [24, 1000, 1008, 0, 0, 896, 896, 0, 0, 0], [896, 48, 1008, 1008, 0, 0, 896, 0, 0, 0], [896, 48, 1008, 976, 0, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_032.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_033.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_034.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_035.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_036.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0004_excludes (r := [24, 1000, 1008, 0, 0, 896, 896, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_038.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_039.first_cover order) after

theorem typed_original_dispositions_23_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock23.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock23.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock23.extract 40 48).toList = [[896, 48, 976, 992, 0, 0, 896, 0, 0, 0], [992, 1016, 1016, 0, 0, 896, 896, 0, 0, 0], [992, 1016, 952, 0, 0, 896, 896, 0, 0, 0], [992, 952, 984, 0, 0, 896, 896, 0, 0, 0], [1016, 1016, 1016, 0, 0, 896, 896, 0, 0, 0], [1016, 1016, 1000, 0, 0, 896, 896, 0, 0, 0], [1016, 1016, 952, 0, 0, 896, 896, 0, 0, 0], [1016, 1016, 936, 0, 0, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_040.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_041.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_042.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0009_excludes (r := [992, 952, 984, 0, 0, 896, 896, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst023_044.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst023_045.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst023_046.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_047.first_cover order) after

theorem typed_original_dispositions_23_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock23.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock23.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock23.extract 48 56).toList = [[1016, 1000, 1008, 0, 0, 896, 896, 0, 0, 0], [1016, 1000, 952, 0, 0, 896, 896, 0, 0, 0], [1016, 1000, 944, 0, 0, 896, 896, 0, 0, 0], [1016, 952, 984, 0, 0, 896, 896, 0, 0, 0], [1016, 952, 968, 0, 0, 896, 896, 0, 0, 0], [1016, 936, 976, 0, 0, 896, 896, 0, 0, 0], [1000, 1008, 952, 0, 0, 896, 896, 0, 0, 0], [1000, 952, 984, 0, 0, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_048.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_049.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_050.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_051.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_052.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo016_excludes (r := [1016, 936, 976, 0, 0, 896, 896, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_054.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original023_055.excludes order after

theorem typed_original_dispositions_23_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock23.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock23.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock23.extract 56 64).toList = [[1000, 952, 976, 0, 0, 896, 896, 0, 0, 0], [896, 1008, 1008, 1008, 0, 0, 896, 0, 0, 0], [896, 1008, 1008, 976, 0, 0, 896, 0, 0, 0], [896, 1008, 976, 992, 0, 0, 896, 0, 0, 0], [392, 1016, 1016, 0, 0, 896, 896, 0, 0, 0], [392, 1016, 1008, 0, 0, 896, 896, 0, 0, 0], [400, 896, 1008, 1008, 0, 0, 896, 0, 0, 0], [400, 896, 1008, 992, 0, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo016_excludes (r := [1000, 952, 976, 0, 0, 896, 896, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst023_057.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst023_058.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_059.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst023_060.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_061.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst023_062.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric023_063.first_cover order) after

#print axioms typed_original_dispositions_23_032
#print axioms typed_original_dispositions_23_040
#print axioms typed_original_dispositions_23_048
#print axioms typed_original_dispositions_23_056
end FiniteTopology.R865TenTargetReplay
