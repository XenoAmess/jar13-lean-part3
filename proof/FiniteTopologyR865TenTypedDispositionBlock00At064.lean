module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0776
public import FiniteTopologyR865OriginalTenGeometricDonors0736
public import FiniteTopologyR865TenOriginalFirstTwoWindow0003
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0420
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0184
public import FiniteTopologyR865OriginalTenImmediateOrdTwo000
public import FiniteTopologyR865OriginalTenGeometricDonors1604
public import FiniteTopologyR865OriginalTenGeometricDonors1080
public import FiniteTopologyR865OriginalTenGeometricDonors0748
public import FiniteTopologyR865OriginalTenGeometricDonors0916
public import FiniteTopologyR865OriginalTenGeometricDonors0752
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0672
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0412
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0676
public import FiniteTopologyR865OriginalTenGeometricDonors0840
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0356
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0296
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0508
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0616
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0424
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0228
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0444
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0504

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_00_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock00.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock00.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock00.extract 64 72).toList = [[272, 960, 1008, 992, 0, 0, 768, 768, 0, 0], [272, 960, 1008, 880, 0, 0, 768, 768, 0, 0], [272, 960, 1008, 864, 0, 0, 768, 768, 0, 0], [272, 960, 992, 880, 0, 0, 768, 768, 0, 0], [272, 960, 880, 944, 0, 0, 768, 768, 0, 0], [272, 960, 880, 928, 0, 0, 768, 768, 0, 0], [272, 1008, 1008, 1008, 0, 0, 768, 768, 0, 0], [272, 1008, 1008, 976, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_064.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_065.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0003_excludes (r := [272, 960, 1008, 864, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_067.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_068.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo000_excludes (r := [272, 960, 880, 928, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_070.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_071.first_cover order) after

theorem typed_original_dispositions_00_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock00.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock00.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock00.extract 72 80).toList = [[272, 1008, 1008, 992, 0, 0, 768, 768, 0, 0], [272, 1008, 1008, 880, 0, 0, 768, 768, 0, 0], [272, 1008, 1008, 848, 0, 0, 768, 768, 0, 0], [272, 1008, 1008, 864, 0, 0, 768, 768, 0, 0], [272, 1008, 976, 992, 0, 0, 768, 768, 0, 0], [272, 1008, 976, 880, 0, 0, 768, 768, 0, 0], [272, 1008, 976, 864, 0, 0, 768, 768, 0, 0], [272, 1008, 992, 992, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_072.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_073.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_074.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_075.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_076.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_077.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_078.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_079.excludes order after

theorem typed_original_dispositions_00_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock00.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock00.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock00.extract 80 88).toList = [[272, 1008, 992, 880, 0, 0, 768, 768, 0, 0], [272, 1008, 992, 848, 0, 0, 768, 768, 0, 0], [272, 1008, 992, 864, 0, 0, 768, 768, 0, 0], [272, 1008, 880, 944, 0, 0, 768, 768, 0, 0], [272, 1008, 880, 912, 0, 0, 768, 768, 0, 0], [272, 1008, 880, 928, 0, 0, 768, 768, 0, 0], [272, 1008, 848, 928, 0, 0, 768, 768, 0, 0], [272, 1008, 864, 928, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric000_080.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_081.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_082.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_083.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_084.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_085.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo000_excludes (r := [272, 1008, 848, 928, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo000_excludes (r := [272, 1008, 864, 928, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_00_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock00.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock00.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock00.extract 88 96).toList = [[272, 976, 992, 992, 0, 0, 768, 768, 0, 0], [272, 976, 992, 880, 0, 0, 768, 768, 0, 0], [272, 976, 992, 864, 0, 0, 768, 768, 0, 0], [272, 976, 880, 944, 0, 0, 768, 768, 0, 0], [272, 976, 880, 928, 0, 0, 768, 768, 0, 0], [272, 976, 864, 928, 0, 0, 768, 768, 0, 0], [272, 992, 992, 880, 0, 0, 768, 768, 0, 0], [272, 992, 992, 848, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_088.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_089.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_090.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_091.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo000_excludes (r := [272, 976, 880, 928, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo000_excludes (r := [272, 976, 864, 928, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_094.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original000_095.excludes order after

#print axioms typed_original_dispositions_00_064
#print axioms typed_original_dispositions_00_072
#print axioms typed_original_dispositions_00_080
#print axioms typed_original_dispositions_00_088
end FiniteTopology.R865TenTargetReplay
