module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstTwoWindow0057
public import FiniteTopologyR865OriginalTenGeometricDonors1396
public import FiniteTopologyR865TenSplitMixed011_034Terminal
public import FiniteTopologyR865TenSplitMixed011_035Terminal
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors011_036
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors010_044
public import FiniteTopologyR865OriginalTenGeometricDonors0256
public import FiniteTopologyR865OriginalTenGeometricDonors0356
public import FiniteTopologyR865OriginalTenGeometricDonors0360
public import FiniteTopologyR865OriginalTenGeometricDonors0488
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors011_046
public import FiniteTopologyR865OriginalTenGeometricDonors0260
public import FiniteTopologyR865OriginalTenGeometricDonors0436
public import FiniteTopologyR865TenOriginalFirstTwoWindow0000
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1276
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1272
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0888
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0872
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0260
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0392
public import FiniteTopologyR865TenOriginalFirstTwoWindow0075
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1584
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1544
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1484
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1548
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1336

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_11_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock11.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock11.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock11.extract 32 40).toList = [[880, 48, 960, 960, 0, 0, 0, 768, 0, 0], [1016, 1016, 1008, 992, 96, 0, 0, 0, 0, 0], [880, 1008, 1008, 1008, 0, 0, 0, 768, 0, 0], [880, 1008, 1008, 944, 0, 0, 0, 768, 0, 0], [880, 1008, 1008, 912, 0, 0, 0, 768, 0, 0], [880, 1008, 944, 944, 0, 0, 0, 768, 0, 0], [880, 1008, 944, 976, 0, 0, 0, 768, 0, 0], [880, 1008, 944, 912, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0057_excludes (r := [880, 48, 960, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_033.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed011_034.verified_original_disposition
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed011_035.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst011_036.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst011_037.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst011_038.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst011_039.first_cover_on_original order) after

theorem typed_original_dispositions_11_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock11.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock11.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock11.extract 40 48).toList = [[880, 1008, 944, 960, 0, 0, 0, 768, 0, 0], [880, 1008, 912, 912, 0, 0, 0, 768, 0, 0], [880, 1008, 912, 928, 0, 0, 0, 768, 0, 0], [880, 944, 944, 960, 0, 0, 0, 768, 0, 0], [880, 944, 976, 944, 0, 0, 0, 768, 0, 0], [880, 944, 976, 912, 0, 0, 0, 768, 0, 0], [880, 944, 976, 992, 0, 0, 0, 768, 0, 0], [880, 944, 976, 928, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst011_040.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_041.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_042.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_043.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_044.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_045.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst011_046.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_047.first_cover order) after

theorem typed_original_dispositions_11_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock11.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock11.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock11.extract 48 56).toList = [[880, 944, 960, 912, 0, 0, 0, 768, 0, 0], [880, 944, 960, 960, 0, 0, 0, 768, 0, 0], [880, 912, 928, 960, 0, 0, 0, 768, 0, 0], [776, 1008, 1016, 0, 768, 768, 768, 768, 0, 0], [776, 1016, 1016, 0, 768, 768, 768, 768, 0, 0], [784, 768, 992, 1008, 0, 768, 768, 768, 0, 0], [784, 768, 1008, 1008, 0, 768, 768, 768, 0, 0], [800, 768, 768, 960, 992, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_048.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_049.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0000_excludes (r := [880, 912, 928, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_051.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_052.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_053.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_054.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_055.excludes order after

theorem typed_original_dispositions_11_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock11.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock11.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock11.extract 56 64).toList = [[800, 768, 768, 992, 992, 0, 768, 768, 0, 0], [832, 768, 768, 768, 960, 960, 0, 768, 0, 0], [1016, 1016, 1008, 896, 384, 384, 384, 0, 0, 0], [1016, 1016, 944, 896, 384, 384, 384, 0, 0, 0], [1016, 1016, 912, 896, 384, 384, 384, 0, 0, 0], [1016, 952, 1008, 896, 384, 384, 384, 0, 0, 0], [1016, 952, 976, 896, 384, 384, 384, 0, 0, 0], [1016, 952, 960, 896, 384, 384, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_056.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0075_excludes (r := [832, 768, 768, 768, 960, 960, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_058.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_059.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_060.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_061.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_062.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original011_063.excludes order after

#print axioms typed_original_dispositions_11_032
#print axioms typed_original_dispositions_11_040
#print axioms typed_original_dispositions_11_048
#print axioms typed_original_dispositions_11_056
end FiniteTopology.R865TenTargetReplay
