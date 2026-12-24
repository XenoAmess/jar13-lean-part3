module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0592
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0520
public import FiniteTopologyR865OriginalTenImmediateOrdTwo028
public import FiniteTopologyR865OriginalTenGeometricDonors1652
public import FiniteTopologyR865OriginalTenGeometricDonors1552
public import FiniteTopologyR865OriginalTenGeometricDonors1468
public import FiniteTopologyR865OriginalTenGeometricDonors0660
public import FiniteTopologyR865OriginalTenGeometricDonors0420
public import FiniteTopologyR865OriginalTenGeometricDonors0484
public import FiniteTopologyR865OriginalTenGeometricDonors0568
public import FiniteTopologyR865OriginalTenGeometricDonors1732
public import FiniteTopologyR865OriginalTenGeometricDonors1740
public import FiniteTopologyR865OriginalTenGeometricDonors1524
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0292
public import FiniteTopologyR865OriginalTenGeometricDonors1600
public import FiniteTopologyR865OriginalTenGeometricDonors1584
public import FiniteTopologyR865OriginalTenGeometricDonors1424
public import FiniteTopologyR865OriginalTenGeometricDonors1340
public import FiniteTopologyR865OriginalTenGeometricDonors1416
public import FiniteTopologyR865OriginalTenGeometricDonors0572
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0240
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0404
public import FiniteTopologyR865OriginalTenGeometricDonors1700

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_38_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock38.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock38.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock38.extract 32 40).toList = [[976, 880, 944, 848, 0, 0, 768, 768, 0, 0], [976, 880, 944, 864, 0, 0, 768, 768, 0, 0], [976, 880, 912, 864, 0, 0, 768, 768, 0, 0], [976, 880, 928, 848, 0, 0, 768, 768, 0, 0], [976, 880, 928, 864, 0, 0, 768, 768, 0, 0], [976, 880, 928, 912, 0, 0, 768, 768, 0, 0], [976, 880, 928, 928, 0, 0, 768, 768, 0, 0], [976, 1016, 1016, 0, 768, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_032.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_033.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo028_excludes (r := [976, 880, 912, 864, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo028_excludes (r := [976, 880, 928, 848, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo028_excludes (r := [976, 880, 928, 864, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo028_excludes (r := [976, 880, 928, 912, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo028_excludes (r := [976, 880, 928, 928, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_039.first_cover order) after

theorem typed_original_dispositions_38_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock38.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock38.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock38.extract 40 48).toList = [[976, 1016, 1000, 0, 768, 960, 0, 768, 0, 0], [976, 864, 912, 864, 0, 0, 768, 768, 0, 0], [976, 864, 928, 848, 0, 0, 768, 768, 0, 0], [768, 992, 992, 992, 992, 0, 0, 768, 0, 0], [768, 992, 992, 992, 928, 0, 0, 768, 0, 0], [768, 992, 992, 928, 928, 0, 0, 768, 0, 0], [768, 992, 992, 928, 960, 0, 0, 768, 0, 0], [880, 880, 912, 912, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_040.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo028_excludes (r := [976, 864, 912, 864, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo028_excludes (r := [976, 864, 928, 848, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_043.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_044.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_045.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_046.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_047.first_cover order) after

theorem typed_original_dispositions_38_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock38.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock38.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock38.extract 48 56).toList = [[880, 880, 912, 928, 0, 0, 768, 768, 0, 0], [768, 1016, 1016, 992, 992, 0, 0, 768, 0, 0], [1020, 1020, 768, 992, 992, 0, 0, 768, 0, 0], [992, 1016, 1016, 768, 992, 0, 0, 768, 0, 0], [768, 992, 928, 960, 928, 0, 0, 768, 0, 0], [968, 1008, 1016, 0, 768, 960, 0, 768, 0, 0], [968, 1016, 1016, 0, 768, 960, 0, 768, 0, 0], [768, 976, 1008, 1008, 0, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_048.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_049.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_050.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_051.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_052.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_053.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_054.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_055.first_cover order) after

theorem typed_original_dispositions_38_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock38.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock38.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock38.extract 56 64).toList = [[880, 944, 880, 944, 0, 0, 768, 768, 0, 0], [880, 944, 880, 912, 0, 0, 768, 768, 0, 0], [880, 944, 848, 912, 0, 0, 768, 768, 0, 0], [880, 944, 848, 928, 0, 0, 768, 768, 0, 0], [880, 912, 864, 912, 0, 0, 768, 768, 0, 0], [880, 912, 928, 848, 0, 0, 768, 768, 0, 0], [1020, 1020, 0, 768, 960, 960, 0, 768, 0, 0], [768, 1016, 1016, 0, 960, 960, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_056.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_057.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_058.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_059.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_060.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_061.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_062.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_063.first_cover order) after

#print axioms typed_original_dispositions_38_032
#print axioms typed_original_dispositions_38_040
#print axioms typed_original_dispositions_38_048
#print axioms typed_original_dispositions_38_056
end FiniteTopology.R865TenTargetReplay
