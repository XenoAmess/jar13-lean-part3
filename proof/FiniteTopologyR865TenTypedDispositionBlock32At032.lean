module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1600
public import FiniteTopologyR865TenOriginalFirstTwoWindow0035
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1512
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors017_014
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors004_021
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors032_037
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1372
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1456
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1268
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1568
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors007_083
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1388
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1212
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors009_112
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0908
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0124
public import FiniteTopologyR865OriginalTenGeometricDonors1028
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors026_006
public import FiniteTopologyR865OriginalTenGeometricDonors1032
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0636
public import FiniteTopologyR865OriginalTenGeometricDonors0652
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors023_058
public import FiniteTopologyR865OriginalTenGeometricDonors0728
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0272
public import FiniteTopologyR865OriginalTenGeometricDonors0208
public import FiniteTopologyR865OriginalTenGeometricDonors0304
public import FiniteTopologyR865TenOriginalFirstTwoWindow0088
public import FiniteTopologyR865OriginalTenGeometricDonors1568
public import FiniteTopologyR865OriginalTenGeometricDonors1448
public import FiniteTopologyR865OriginalTenGeometricDonors1468

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_32_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock32.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock32.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock32.extract 32 40).toList = [[952, 984, 1000, 896, 896, 896, 384, 0, 0, 0], [952, 984, 992, 896, 896, 896, 384, 0, 0, 0], [384, 1008, 944, 976, 896, 896, 896, 0, 0, 0], [896, 1008, 1008, 1008, 896, 896, 384, 0, 0, 0], [896, 1008, 1008, 944, 896, 896, 384, 0, 0, 0], [896, 1008, 1008, 976, 896, 896, 384, 0, 0, 0], [896, 1008, 1008, 960, 896, 896, 384, 0, 0, 0], [896, 1008, 944, 976, 896, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_032.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0035_excludes (r := [952, 984, 992, 896, 896, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_034.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst032_035.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst032_036.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst032_037.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_038.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_039.excludes order after

theorem typed_original_dispositions_32_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock32.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock32.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock32.extract 40 48).toList = [[896, 1008, 944, 960, 896, 896, 384, 0, 0, 0], [984, 1000, 1008, 896, 896, 896, 384, 0, 0, 0], [984, 1000, 944, 896, 896, 896, 384, 0, 0, 0], [896, 1008, 976, 992, 896, 896, 384, 0, 0, 0], [896, 384, 992, 992, 992, 896, 896, 0, 0, 0], [384, 944, 976, 992, 896, 896, 896, 0, 0, 0], [896, 944, 976, 992, 896, 896, 384, 0, 0, 0], [896, 896, 992, 992, 992, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_040.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_041.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0035_excludes (r := [984, 1000, 944, 896, 896, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_043.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst032_044.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_045.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_046.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst032_047.first_cover_on_original order) after

theorem typed_original_dispositions_32_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock32.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock32.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock32.extract 48 56).toList = [[896, 896, 992, 992, 960, 896, 384, 0, 0, 0], [832, 832, 832, 960, 960, 960, 0, 768, 0, 0], [792, 992, 1016, 0, 0, 768, 768, 768, 0, 0], [792, 1016, 1016, 0, 0, 768, 768, 768, 0, 0], [792, 1016, 1000, 0, 0, 768, 768, 768, 0, 0], [792, 1000, 1008, 0, 0, 768, 768, 768, 0, 0], [816, 768, 960, 1008, 0, 0, 768, 768, 0, 0], [816, 768, 1008, 1008, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_048.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_049.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_050.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst032_051.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_052.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_053.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_054.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst032_055.first_cover_on_original order) after

theorem typed_original_dispositions_32_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock32.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock32.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock32.extract 56 64).toList = [[816, 768, 1008, 976, 0, 0, 768, 768, 0, 0], [816, 768, 976, 992, 0, 0, 768, 768, 0, 0], [864, 768, 768, 992, 992, 0, 0, 768, 0, 0], [864, 768, 768, 992, 928, 0, 0, 768, 0, 0], [864, 768, 768, 928, 960, 0, 0, 768, 0, 0], [1016, 1016, 1008, 960, 192, 192, 0, 0, 0, 0], [1016, 1016, 976, 960, 192, 192, 0, 0, 0, 0], [1016, 984, 1008, 960, 192, 192, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_056.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_057.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_058.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_059.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0088_excludes (r := [864, 768, 768, 928, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_061.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_062.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_063.first_cover order) after

#print axioms typed_original_dispositions_32_032
#print axioms typed_original_dispositions_32_040
#print axioms typed_original_dispositions_32_048
#print axioms typed_original_dispositions_32_056
end FiniteTopology.R865TenTargetReplay
