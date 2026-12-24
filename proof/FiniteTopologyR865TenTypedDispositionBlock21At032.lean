module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1256
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1000
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1104
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0780
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0848
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0580
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0368
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0064
public import FiniteTopologyR865TenSplitMixed021_041Terminal
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1440
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1244
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1292
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0648
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1748
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1096
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0504
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1740
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1724
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1644
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1684
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1708
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1620
public import FiniteTopologyR865OriginalTenImmediateOrdTwo013
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1700
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1744

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_21_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock21.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock21.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock21.extract 32 40).toList = [[896, 1008, 1008, 944, 384, 640, 768, 0, 0, 0], [896, 1008, 1008, 912, 384, 640, 768, 0, 0, 0], [896, 1008, 944, 976, 384, 640, 768, 0, 0, 0], [896, 1008, 944, 960, 384, 640, 768, 0, 0, 0], [896, 768, 992, 992, 992, 384, 640, 0, 0, 0], [896, 768, 992, 992, 928, 384, 640, 0, 0, 0], [896, 944, 976, 992, 384, 640, 768, 0, 0, 0], [896, 768, 992, 928, 960, 384, 640, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_032.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_033.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_034.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_035.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_036.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_037.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_038.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_039.excludes order after

theorem typed_original_dispositions_21_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock21.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock21.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock21.extract 40 48).toList = [[832, 320, 576, 960, 960, 960, 0, 768, 0, 0], [992, 992, 992, 992, 992, 0, 768, 768, 0, 0], [992, 992, 992, 992, 864, 0, 768, 768, 0, 0], [992, 992, 992, 864, 864, 0, 768, 768, 0, 0], [992, 992, 992, 864, 928, 0, 768, 768, 0, 0], [1020, 1020, 992, 992, 992, 0, 768, 768, 0, 0], [992, 1016, 1016, 992, 992, 0, 768, 768, 0, 0], [992, 992, 864, 864, 864, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_040.excludes order after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed021_041.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_042.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_043.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_044.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_045.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_046.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_047.excludes order after

theorem typed_original_dispositions_21_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock21.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock21.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock21.extract 48 56).toList = [[992, 992, 864, 928, 864, 0, 768, 768, 0, 0], [1020, 1020, 992, 992, 864, 0, 768, 768, 0, 0], [864, 1016, 1016, 992, 992, 0, 768, 768, 0, 0], [992, 1016, 1016, 992, 864, 0, 768, 768, 0, 0], [976, 976, 1008, 1008, 768, 960, 0, 768, 0, 0], [1016, 1016, 1016, 992, 992, 0, 768, 768, 0, 0], [968, 1008, 1016, 768, 960, 960, 0, 768, 0, 0], [968, 1016, 1016, 768, 960, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_048.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_049.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_050.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_051.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_052.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_053.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_054.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_055.excludes order after

theorem typed_original_dispositions_21_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock21.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock21.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock21.extract 56 64).toList = [[976, 960, 1008, 1008, 768, 960, 0, 768, 0, 0], [992, 864, 928, 864, 864, 0, 768, 768, 0, 0], [992, 864, 928, 864, 928, 0, 768, 768, 0, 0], [1020, 1020, 992, 864, 928, 0, 768, 768, 0, 0], [928, 1016, 1016, 992, 864, 0, 768, 768, 0, 0], [992, 1016, 1016, 864, 928, 0, 768, 768, 0, 0], [976, 848, 1008, 1008, 768, 960, 0, 768, 0, 0], [1016, 1016, 1008, 992, 864, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_056.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo013_excludes (r := [992, 864, 928, 864, 864, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo013_excludes (r := [992, 864, 928, 864, 928, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo013_excludes (r := [1020, 1020, 992, 864, 928, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo013_excludes (r := [928, 1016, 1016, 992, 864, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_061.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_062.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original021_063.excludes order after

#print axioms typed_original_dispositions_21_032
#print axioms typed_original_dispositions_21_040
#print axioms typed_original_dispositions_21_048
#print axioms typed_original_dispositions_21_056
end FiniteTopology.R865TenTargetReplay
