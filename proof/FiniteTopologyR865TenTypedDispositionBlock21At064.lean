module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1688
public import FiniteTopologyR865TenOriginalFirstTwoWindow0005
public import FiniteTopologyR865OriginalTenGeometricDonors1128
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0764
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0656
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0212
public import FiniteTopologyR865OriginalTenGeometricDonors0704
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0200
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0276
public import FiniteTopologyR865OriginalTenGeometricDonors0284
public import FiniteTopologyR865TenOriginalFirstTwoWindow0053
public import FiniteTopologyR865TenOriginalFirstTwoWindow0060
public import FiniteTopologyR865OriginalTenGeometricDonors1440
public import FiniteTopologyR865OriginalTenGeometricDonors1360
public import FiniteTopologyR865TenOriginalFirstTwoWindow0012
public import FiniteTopologyR865OriginalTenGeometricDonors1188
public import FiniteTopologyR865OriginalTenGeometricDonors0780
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1000
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0284
public import FiniteTopologyR865OriginalTenGeometricDonors1016
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0456
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0560
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0424
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0232
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0336
public import FiniteTopologyR865OriginalTenImmediateOrdTwo013

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_21_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock21.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock21.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock21.extract 64 72).toList = [[976, 1008, 1008, 1008, 768, 960, 0, 768, 0, 0], [280, 992, 1016, 0, 0, 768, 768, 768, 0, 0], [280, 1016, 1016, 0, 0, 768, 768, 768, 0, 0], [280, 1016, 1000, 0, 0, 768, 768, 768, 0, 0], [280, 1000, 1008, 0, 0, 768, 768, 768, 0, 0], [304, 768, 960, 1008, 0, 0, 768, 768, 0, 0], [304, 768, 1008, 1008, 0, 0, 768, 768, 0, 0], [304, 768, 1008, 976, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_064.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0005_excludes (r := [280, 992, 1016, 0, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric021_066.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_067.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_068.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_069.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric021_070.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_071.excludes order after

theorem typed_original_dispositions_21_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock21.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock21.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock21.extract 72 80).toList = [[304, 768, 976, 992, 0, 0, 768, 768, 0, 0], [352, 768, 768, 992, 992, 0, 0, 768, 0, 0], [352, 768, 768, 992, 928, 0, 0, 768, 0, 0], [352, 768, 768, 928, 960, 0, 0, 768, 0, 0], [1016, 1016, 1008, 448, 576, 576, 0, 0, 0, 0], [1016, 1016, 976, 448, 576, 576, 0, 0, 0, 0], [1016, 984, 1008, 448, 576, 576, 0, 0, 0, 0], [1016, 984, 992, 448, 576, 576, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_072.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric021_073.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0053_excludes (r := [352, 768, 768, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0060_excludes (r := [352, 768, 768, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric021_076.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric021_077.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric021_078.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0012_excludes (r := [1016, 984, 992, 448, 576, 576, 0, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_21_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock21.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock21.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock21.extract 80 88).toList = [[1016, 968, 1008, 448, 576, 576, 0, 0, 0, 0], [576, 1008, 1008, 992, 448, 576, 0, 0, 0, 0], [984, 1000, 1008, 448, 576, 576, 0, 0, 0, 0], [576, 1008, 976, 992, 448, 576, 0, 0, 0, 0], [304, 960, 960, 1008, 0, 0, 768, 768, 0, 0], [304, 960, 960, 880, 0, 0, 768, 768, 0, 0], [304, 960, 1008, 1008, 0, 0, 768, 768, 0, 0], [304, 960, 1008, 976, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric021_080.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric021_081.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_082.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric021_083.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_084.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_085.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric021_086.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_087.excludes order after

theorem typed_original_dispositions_21_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock21.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock21.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock21.extract 88 96).toList = [[304, 960, 1008, 880, 0, 0, 768, 768, 0, 0], [304, 960, 1008, 848, 0, 0, 768, 768, 0, 0], [304, 960, 976, 992, 0, 0, 768, 768, 0, 0], [304, 960, 976, 880, 0, 0, 768, 768, 0, 0], [304, 960, 976, 864, 0, 0, 768, 768, 0, 0], [304, 960, 880, 944, 0, 0, 768, 768, 0, 0], [304, 960, 880, 912, 0, 0, 768, 768, 0, 0], [304, 960, 848, 928, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric021_088.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_089.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_090.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_091.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_092.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_093.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_094.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo013_excludes (r := [304, 960, 848, 928, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_21_064
#print axioms typed_original_dispositions_21_072
#print axioms typed_original_dispositions_21_080
#print axioms typed_original_dispositions_21_088
end FiniteTopology.R865TenTargetReplay
