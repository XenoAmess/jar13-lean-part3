module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors010_039
public import FiniteTopologyR865OriginalTenGeometricDonors0264
public import FiniteTopologyR865OriginalTenGeometricDonors1212
public import FiniteTopologyR865TenSplitMixed017_035Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors0944
public import FiniteTopologyR865OriginalTenGeometricDonors0156
public import FiniteTopologyR865OriginalTenGeometricDonors1120
public import FiniteTopologyR865OriginalTenGeometricDonors0820
public import FiniteTopologyR865OriginalTenGeometricDonors0052
public import FiniteTopologyR865TenOriginalFirstTwoWindow0050
public import FiniteTopologyR865TenOriginalFirstTwoWindow0033
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1160
public import FiniteTopologyR865OriginalTenGeometricDonors1276
public import FiniteTopologyR865OriginalTenGeometricDonors0624
public import FiniteTopologyR865OriginalTenGeometricDonors1216
public import FiniteTopologyR865OriginalTenGeometricDonors0364
public import FiniteTopologyR865OriginalTenGeometricDonors0316
public import FiniteTopologyR865OriginalTenGeometricDonors0268
public import FiniteTopologyR865OriginalTenGeometricDonors0864
public import FiniteTopologyR865TenSplitMixed017_058Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors0948

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_17_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock17.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock17.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock17.extract 32 40).toList = [[912, 432, 1008, 992, 0, 0, 896, 0, 0, 0], [912, 432, 976, 992, 0, 0, 896, 0, 0, 0], [912, 432, 992, 992, 0, 0, 896, 0, 0, 0], [816, 848, 1008, 1008, 0, 0, 0, 768, 0, 0], [816, 848, 1008, 944, 0, 0, 0, 768, 0, 0], [816, 848, 1008, 912, 0, 0, 0, 768, 0, 0], [816, 848, 1008, 992, 0, 0, 0, 768, 0, 0], [816, 848, 1008, 928, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst017_032.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_033.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_034.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed017_035.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_036.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_037.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_038.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_039.first_cover order) after

theorem typed_original_dispositions_17_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock17.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock17.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock17.extract 40 48).toList = [[816, 848, 944, 976, 0, 0, 0, 768, 0, 0], [816, 848, 944, 992, 0, 0, 0, 768, 0, 0], [816, 848, 944, 960, 0, 0, 0, 768, 0, 0], [816, 848, 912, 992, 0, 0, 0, 768, 0, 0], [816, 848, 992, 992, 0, 0, 0, 768, 0, 0], [816, 848, 992, 928, 0, 0, 0, 768, 0, 0], [816, 848, 928, 960, 0, 0, 0, 768, 0, 0], [1020, 1020, 480, 736, 800, 0, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_040.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_041.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_042.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_043.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_044.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_045.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0050_excludes (r := [816, 848, 928, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0033_excludes (r := [1020, 1020, 480, 736, 800, 0, 0, 0, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_17_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock17.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock17.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock17.extract 48 56).toList = [[800, 1016, 1016, 480, 736, 0, 0, 0, 0, 0], [736, 1016, 1016, 480, 800, 0, 0, 0, 0, 0], [464, 592, 1008, 1008, 0, 960, 0, 0, 0, 0], [432, 688, 1008, 1008, 0, 0, 896, 0, 0, 0], [432, 688, 1008, 976, 0, 0, 896, 0, 0, 0], [432, 688, 976, 976, 0, 0, 896, 0, 0, 0], [432, 688, 976, 992, 0, 0, 896, 0, 0, 0], [456, 1008, 1016, 0, 960, 576, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original017_048.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_049.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_050.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_051.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_052.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_053.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_054.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_055.first_cover order) after

theorem typed_original_dispositions_17_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock17.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock17.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock17.extract 56 64).toList = [[456, 1016, 1016, 0, 960, 576, 0, 0, 0, 0], [464, 576, 1008, 1008, 0, 960, 0, 0, 0, 0], [816, 368, 1008, 1008, 0, 0, 0, 768, 0, 0], [816, 368, 1008, 944, 0, 0, 0, 768, 0, 0], [816, 368, 1008, 976, 0, 0, 0, 768, 0, 0], [816, 368, 1008, 912, 0, 0, 0, 768, 0, 0], [816, 368, 1008, 960, 0, 0, 0, 768, 0, 0], [816, 368, 944, 976, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_056.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_057.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed017_058.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_059.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_060.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_061.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_062.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_063.first_cover order) after

#print axioms typed_original_dispositions_17_032
#print axioms typed_original_dispositions_17_040
#print axioms typed_original_dispositions_17_048
#print axioms typed_original_dispositions_17_056
end FiniteTopology.R865TenTargetReplay
