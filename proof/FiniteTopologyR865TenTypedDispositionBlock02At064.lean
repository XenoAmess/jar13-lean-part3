module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1328
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1144
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors002_080
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1216
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0916
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0936
public import FiniteTopologyR865OriginalTenImmediateOrdTwo002
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1592
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1536
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1552
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1500
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1436
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1464
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1448
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors002_082
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1400
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1404
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1132
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1248
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0592
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1356
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1088
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1220
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1284
public import FiniteTopologyR865TenOriginalFirstTwoWindow0014
public import FiniteTopologyR865TenOriginalFirstTwoWindow0015

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_02_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock02.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock02.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock02.extract 64 72).toList = [[992, 880, 944, 880, 0, 768, 768, 768, 0, 0], [992, 880, 944, 816, 0, 768, 768, 768, 0, 0], [992, 880, 944, 976, 0, 768, 768, 768, 0, 0], [992, 880, 944, 848, 0, 768, 768, 768, 0, 0], [992, 880, 912, 816, 0, 768, 768, 768, 0, 0], [992, 880, 912, 912, 0, 768, 768, 768, 0, 0], [992, 816, 848, 912, 0, 768, 768, 768, 0, 0], [1008, 1008, 1008, 1008, 0, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_064.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_065.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst002_066.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_067.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_068.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_069.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo002_excludes (r := [992, 816, 848, 912, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_071.excludes order after

theorem typed_original_dispositions_02_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock02.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock02.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock02.extract 72 80).toList = [[1008, 1008, 1008, 864, 0, 768, 768, 768, 0, 0], [1008, 1008, 1008, 880, 0, 768, 768, 768, 0, 0], [1008, 1008, 1008, 816, 0, 768, 768, 768, 0, 0], [1008, 1008, 864, 864, 0, 768, 768, 768, 0, 0], [1008, 1008, 864, 880, 0, 768, 768, 768, 0, 0], [1008, 1008, 864, 928, 0, 768, 768, 768, 0, 0], [1008, 1008, 864, 944, 0, 768, 768, 768, 0, 0], [1008, 1008, 864, 816, 0, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_072.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_073.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_074.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_075.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_076.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_077.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_078.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_079.excludes order after

theorem typed_original_dispositions_02_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock02.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock02.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock02.extract 80 88).toList = [[1008, 1008, 864, 912, 0, 768, 768, 768, 0, 0], [1008, 1008, 880, 880, 0, 768, 768, 768, 0, 0], [1008, 1008, 880, 944, 0, 768, 768, 768, 0, 0], [1008, 1008, 880, 816, 0, 768, 768, 768, 0, 0], [1008, 1008, 880, 912, 0, 768, 768, 768, 0, 0], [1008, 1008, 816, 816, 0, 768, 768, 768, 0, 0], [1008, 1008, 816, 848, 0, 768, 768, 768, 0, 0], [1020, 1020, 1008, 1008, 0, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst002_080.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_081.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst002_082.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_083.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_084.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_085.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_086.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_087.excludes order after

theorem typed_original_dispositions_02_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock02.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock02.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock02.extract 88 96).toList = [[1008, 864, 864, 944, 0, 768, 768, 768, 0, 0], [1008, 864, 864, 912, 0, 768, 768, 768, 0, 0], [1008, 864, 880, 912, 0, 768, 768, 768, 0, 0], [1008, 864, 928, 880, 0, 768, 768, 768, 0, 0], [1008, 864, 928, 816, 0, 768, 768, 768, 0, 0], [1008, 864, 928, 976, 0, 768, 768, 768, 0, 0], [1008, 864, 928, 848, 0, 768, 768, 768, 0, 0], [1008, 864, 944, 880, 0, 768, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_088.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_089.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_090.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_091.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0014_excludes (r := [1008, 864, 928, 816, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_093.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0015_excludes (r := [1008, 864, 928, 848, 0, 768, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original002_095.excludes order after

#print axioms typed_original_dispositions_02_064
#print axioms typed_original_dispositions_02_072
#print axioms typed_original_dispositions_02_080
#print axioms typed_original_dispositions_02_088
end FiniteTopology.R865TenTargetReplay
