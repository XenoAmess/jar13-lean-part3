module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1612
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1580
public import FiniteTopologyR865TenOriginalFirstTwoWindow0037
public import FiniteTopologyR865TenOriginalFirstTwoWindow0031
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1552
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1428
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1440
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1476
public import FiniteTopologyR865OriginalTenImmediateOrdTwo022
public import FiniteTopologyR865OriginalTenGeometricDonors1648
public import FiniteTopologyR865OriginalTenGeometricDonors1568
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1392
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1564
public import FiniteTopologyR865TenOriginalFirstTwoWindow0026
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1496
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1444
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1176
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1364
public import FiniteTopologyR865OriginalTenGeometricDonors1552
public import FiniteTopologyR865OriginalTenGeometricDonors1524
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1424
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1268

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_34_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock34.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock34.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock34.extract 64 72).toList = [[1016, 952, 984, 896, 896, 384, 384, 0, 0, 0], [1016, 952, 1000, 896, 896, 384, 384, 0, 0, 0], [1016, 952, 968, 896, 896, 384, 384, 0, 0, 0], [1016, 952, 480, 896, 896, 384, 384, 0, 0, 0], [1016, 952, 992, 896, 896, 384, 384, 0, 0, 0], [1016, 952, 960, 896, 896, 384, 384, 0, 0, 0], [1016, 920, 1000, 896, 896, 384, 384, 0, 0, 0], [1016, 920, 480, 896, 896, 384, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_064.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_065.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0037_excludes (r := [1016, 952, 968, 896, 896, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0031_excludes (r := [1016, 952, 480, 896, 896, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_068.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_069.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0037_excludes (r := [1016, 920, 1000, 896, 896, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_071.excludes order after

theorem typed_original_dispositions_34_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock34.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock34.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock34.extract 72 80).toList = [[1016, 920, 992, 896, 896, 384, 384, 0, 0, 0], [1016, 1000, 1008, 896, 896, 384, 384, 0, 0, 0], [1016, 1000, 944, 896, 896, 384, 384, 0, 0, 0], [1016, 936, 976, 896, 896, 384, 384, 0, 0, 0], [384, 1008, 1008, 1008, 896, 896, 384, 0, 0, 0], [384, 1008, 1008, 944, 896, 896, 384, 0, 0, 0], [384, 1008, 1008, 976, 896, 896, 384, 0, 0, 0], [384, 1008, 1008, 960, 896, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_072.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo022_excludes (r := [1016, 1000, 1008, 896, 896, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo022_excludes (r := [1016, 1000, 944, 896, 896, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo022_excludes (r := [1016, 936, 976, 896, 896, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_076.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_077.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_078.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_079.excludes order after

theorem typed_original_dispositions_34_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock34.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock34.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock34.extract 80 88).toList = [[952, 984, 1000, 896, 896, 384, 384, 0, 0, 0], [952, 984, 480, 896, 896, 384, 384, 0, 0, 0], [952, 984, 992, 896, 896, 384, 384, 0, 0, 0], [384, 1008, 944, 976, 896, 896, 384, 0, 0, 0], [384, 1008, 944, 960, 896, 896, 384, 0, 0, 0], [952, 1000, 1008, 896, 896, 384, 384, 0, 0, 0], [952, 1000, 976, 896, 896, 384, 384, 0, 0, 0], [384, 1008, 976, 992, 896, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_080.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0026_excludes (r := [952, 984, 480, 896, 896, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_082.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_083.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_084.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo022_excludes (r := [952, 1000, 1008, 896, 896, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo022_excludes (r := [952, 1000, 976, 896, 896, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo022_excludes (r := [384, 1008, 976, 992, 896, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_34_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock34.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock34.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock34.extract 88 96).toList = [[384, 384, 992, 992, 992, 896, 896, 0, 0, 0], [920, 1000, 1008, 896, 896, 384, 384, 0, 0, 0], [384, 944, 976, 992, 896, 896, 384, 0, 0, 0], [896, 1008, 1008, 1008, 896, 384, 384, 0, 0, 0], [896, 1008, 1008, 944, 896, 384, 384, 0, 0, 0], [896, 1008, 1008, 480, 896, 384, 384, 0, 0, 0], [896, 1008, 1008, 992, 896, 384, 384, 0, 0, 0], [896, 1008, 1008, 928, 896, 384, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_088.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo022_excludes (r := [920, 1000, 1008, 896, 896, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo022_excludes (r := [384, 944, 976, 992, 896, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_091.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric034_092.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_093.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_094.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original034_095.excludes order after

#print axioms typed_original_dispositions_34_064
#print axioms typed_original_dispositions_34_072
#print axioms typed_original_dispositions_34_080
#print axioms typed_original_dispositions_34_088
end FiniteTopology.R865TenTargetReplay
