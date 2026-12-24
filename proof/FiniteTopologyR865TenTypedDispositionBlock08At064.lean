module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0304
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0360
public import FiniteTopologyR865OriginalTenGeometricDonors1100
public import FiniteTopologyR865OriginalTenGeometricDonors0036
public import FiniteTopologyR865TenOriginalFirstTwoWindow0081
public import FiniteTopologyR865TenOriginalFirstTwoWindow0118
public import FiniteTopologyR865TenOriginalFirstTwoWindow0108
public import FiniteTopologyR865TenOriginalFirstTwoWindow0075
public import FiniteTopologyR865TenOriginalFirstTwoWindow0028
public import FiniteTopologyR865TenOriginalFirstTwoWindow0047
public import FiniteTopologyR865TenOriginalFirstTwoWindow0119
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1516
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1448
public import FiniteTopologyR865OriginalTenGeometricDonors1348
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1272
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1252
public import FiniteTopologyR865OriginalTenImmediateOrdTwo006
public import FiniteTopologyR865TenOriginalFirstTwoWindow0025
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1196
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1092
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1200
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0780
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1052
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0828
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0796
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0680
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1120

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_08_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock08.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock08.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock08.extract 64 72).toList = [[400, 656, 992, 1008, 0, 384, 768, 0, 0, 0], [400, 656, 1008, 1008, 0, 384, 768, 0, 0, 0], [800, 352, 576, 992, 992, 0, 0, 768, 0, 0], [800, 352, 576, 992, 928, 0, 0, 768, 0, 0], [800, 352, 576, 992, 960, 0, 0, 768, 0, 0], [800, 352, 576, 928, 928, 0, 0, 768, 0, 0], [800, 352, 576, 928, 960, 0, 0, 768, 0, 0], [800, 352, 576, 960, 960, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_064.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_065.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_066.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_067.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_068.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0081_excludes (r := [800, 352, 576, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0081_excludes (r := [800, 352, 576, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0118_excludes (r := [800, 352, 576, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_08_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock08.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock08.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock08.extract 72 80).toList = [[352, 608, 288, 992, 992, 0, 0, 768, 0, 0], [352, 608, 288, 992, 928, 0, 0, 768, 0, 0], [352, 608, 288, 992, 960, 0, 0, 768, 0, 0], [352, 608, 288, 928, 928, 0, 0, 768, 0, 0], [352, 608, 288, 928, 960, 0, 0, 768, 0, 0], [352, 608, 288, 960, 960, 0, 0, 768, 0, 0], [1016, 1016, 1000, 448, 704, 320, 0, 0, 0, 0], [1016, 1016, 968, 448, 704, 320, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0108_excludes (r := [352, 608, 288, 992, 992, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0075_excludes (r := [352, 608, 288, 992, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0075_excludes (r := [352, 608, 288, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0028_excludes (r := [352, 608, 288, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0047_excludes (r := [352, 608, 288, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0119_excludes (r := [352, 608, 288, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_078.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_079.excludes order after

theorem typed_original_dispositions_08_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock08.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock08.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock08.extract 80 88).toList = [[1016, 1016, 992, 448, 704, 320, 0, 0, 0, 0], [1016, 1016, 864, 448, 704, 320, 0, 0, 0, 0], [1016, 984, 1000, 448, 704, 320, 0, 0, 0, 0], [1016, 984, 992, 448, 704, 320, 0, 0, 0, 0], [1016, 984, 864, 448, 704, 320, 0, 0, 0, 0], [1016, 1000, 1008, 448, 704, 320, 0, 0, 0, 0], [1016, 1000, 976, 448, 704, 320, 0, 0, 0, 0], [1016, 968, 1008, 448, 704, 320, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric008_080.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_081.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_082.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_083.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo006_excludes (r := [1016, 984, 864, 448, 704, 320, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0025_excludes (r := [1016, 1000, 1008, 448, 704, 320, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_086.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo006_excludes (r := [1016, 968, 1008, 448, 704, 320, 0, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_08_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock08.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock08.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock08.extract 88 96).toList = [[320, 1008, 1008, 976, 448, 704, 0, 0, 0, 0], [984, 1000, 1008, 448, 704, 320, 0, 0, 0, 0], [320, 1008, 976, 992, 448, 704, 0, 0, 0, 0], [400, 992, 992, 1008, 0, 896, 640, 0, 0, 0], [400, 992, 992, 944, 0, 896, 640, 0, 0, 0], [400, 992, 992, 976, 0, 896, 640, 0, 0, 0], [400, 992, 992, 720, 0, 896, 640, 0, 0, 0], [400, 992, 1008, 1008, 0, 896, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_088.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_089.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_090.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_091.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_092.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_093.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_094.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original008_095.excludes order after

#print axioms typed_original_dispositions_08_064
#print axioms typed_original_dispositions_08_072
#print axioms typed_original_dispositions_08_080
#print axioms typed_original_dispositions_08_088
end FiniteTopology.R865TenTargetReplay
