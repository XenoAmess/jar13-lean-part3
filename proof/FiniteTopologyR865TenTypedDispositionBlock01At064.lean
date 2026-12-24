module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenImmediateOrdTwo002
public import FiniteTopologyR865TenOriginalFirstTwoWindow0026
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1084
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0752
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0132
public import FiniteTopologyR865TenOriginalFirstTwoWindow0044
public import FiniteTopologyR865OriginalTenGeometricDonors1652
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1516
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1432
public import FiniteTopologyR865TenOriginalFirstTwoWindow0022
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1476
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1308
public import FiniteTopologyR865TenOriginalFirstTwoWindow0014
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors032_069
public import FiniteTopologyR865OriginalTenGeometricDonors1584
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors032_037
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1448
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors029_031
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1324
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1088
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1460
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1140
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1112
public import FiniteTopologyR865OriginalTenGeometricDonors1376

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_01_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock01.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock01.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock01.extract 64 72).toList = [[288, 544, 928, 960, 960, 0, 0, 768, 0, 0], [288, 544, 960, 960, 960, 0, 0, 768, 0, 0], [1020, 1020, 0, 768, 768, 768, 768, 768, 0, 0], [768, 1016, 1016, 0, 768, 768, 768, 768, 0, 0], [768, 768, 1008, 1008, 0, 768, 768, 768, 0, 0], [768, 768, 768, 992, 992, 0, 768, 768, 0, 0], [768, 768, 768, 768, 960, 960, 0, 768, 0, 0], [1008, 1016, 1016, 0, 768, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo002_excludes (r := [288, 544, 928, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo002_excludes (r := [288, 544, 960, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0026_excludes (r := [1020, 1020, 0, 768, 768, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_067.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_068.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_069.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0044_excludes (r := [768, 768, 768, 768, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric001_071.first_cover order) after

theorem typed_original_dispositions_01_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock01.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock01.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock01.extract 72 80).toList = [[1008, 1016, 888, 0, 768, 768, 768, 768, 0, 0], [1008, 1016, 824, 0, 768, 768, 768, 768, 0, 0], [1008, 1016, 792, 0, 768, 768, 768, 768, 0, 0], [1008, 888, 952, 0, 768, 768, 768, 768, 0, 0], [1008, 888, 920, 0, 768, 768, 768, 768, 0, 0], [1008, 888, 904, 0, 768, 768, 768, 768, 0, 0], [1008, 824, 968, 0, 768, 768, 768, 768, 0, 0], [1016, 1016, 1016, 0, 768, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_072.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_073.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0022_excludes (r := [1008, 1016, 792, 0, 768, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_075.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_076.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0014_excludes (r := [1008, 888, 904, 0, 768, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_078.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst001_079.first_cover_on_original order) after

theorem typed_original_dispositions_01_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock01.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock01.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock01.extract 80 88).toList = [[1016, 1016, 880, 0, 768, 768, 768, 768, 0, 0], [1016, 1016, 888, 0, 768, 768, 768, 768, 0, 0], [1016, 1016, 816, 0, 768, 768, 768, 768, 0, 0], [1016, 1016, 824, 0, 768, 768, 768, 768, 0, 0], [1016, 1016, 792, 0, 768, 768, 768, 768, 0, 0], [1016, 880, 952, 0, 768, 768, 768, 768, 0, 0], [1016, 880, 920, 0, 768, 768, 768, 768, 0, 0], [1016, 880, 904, 0, 768, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric001_080.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst001_081.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_082.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst001_083.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_084.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_085.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0022_excludes (r := [1016, 880, 920, 0, 768, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_087.excludes order after

theorem typed_original_dispositions_01_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock01.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock01.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock01.extract 88 96).toList = [[1016, 888, 952, 0, 768, 768, 768, 768, 0, 0], [1016, 888, 912, 0, 768, 768, 768, 768, 0, 0], [1016, 888, 920, 0, 768, 768, 768, 768, 0, 0], [1016, 888, 904, 0, 768, 768, 768, 768, 0, 0], [1016, 816, 968, 0, 768, 768, 768, 768, 0, 0], [1016, 824, 968, 0, 768, 768, 768, 768, 0, 0], [768, 992, 1008, 1008, 0, 768, 768, 768, 0, 0], [768, 992, 1008, 880, 0, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_088.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0022_excludes (r := [1016, 888, 912, 0, 768, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_090.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_091.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_092.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_093.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric001_094.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original001_095.excludes order after

#print axioms typed_original_dispositions_01_064
#print axioms typed_original_dispositions_01_072
#print axioms typed_original_dispositions_01_080
#print axioms typed_original_dispositions_01_088
end FiniteTopology.R865TenTargetReplay
