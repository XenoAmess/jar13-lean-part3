module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors1368
public import FiniteTopologyR865OriginalTenGeometricDonors1248
public import FiniteTopologyR865OriginalTenGeometricDonors1372
public import FiniteTopologyR865OriginalTenGeometricDonors1032
public import FiniteTopologyR865OriginalTenGeometricDonors0728
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors032_069
public import FiniteTopologyR865OriginalTenGeometricDonors1504
public import FiniteTopologyR865OriginalTenGeometricDonors0900
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0768
public import FiniteTopologyR865OriginalTenGeometricDonors0808
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0464
public import FiniteTopologyR865OriginalTenGeometricDonors1336
public import FiniteTopologyR865OriginalTenGeometricDonors0652
public import FiniteTopologyR865TenOriginalFirstTwoWindow0002
public import FiniteTopologyR865TenSplitMixed032_079Terminal
public import FiniteTopologyR865TenSplitMixed032_080Terminal
public import FiniteTopologyR865TenSplitMixed032_081Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors1548
public import FiniteTopologyR865OriginalTenGeometricDonors1612
public import FiniteTopologyR865OriginalTenGeometricDonors0472
public import FiniteTopologyR865OriginalTenGeometricDonors0416
public import FiniteTopologyR865OriginalTenGeometricDonors1516
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0484
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0804
public import FiniteTopologyR865OriginalTenGeometricDonors1552

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_32_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock32.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock32.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock32.extract 64 72).toList = [[1016, 984, 992, 960, 192, 192, 0, 0, 0, 0], [192, 1008, 1008, 992, 960, 192, 0, 0, 0, 0], [984, 1000, 1008, 960, 192, 192, 0, 0, 0, 0], [816, 960, 960, 1008, 0, 0, 768, 768, 0, 0], [816, 960, 960, 880, 0, 0, 768, 768, 0, 0], [816, 960, 1008, 1008, 0, 0, 768, 768, 0, 0], [816, 960, 1008, 976, 0, 0, 768, 768, 0, 0], [816, 960, 1008, 880, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_064.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_065.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_066.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_067.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_068.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst032_069.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_070.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_071.first_cover order) after

theorem typed_original_dispositions_32_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock32.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock32.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock32.extract 72 80).toList = [[816, 960, 1008, 848, 0, 0, 768, 768, 0, 0], [816, 960, 976, 992, 0, 0, 768, 768, 0, 0], [816, 960, 976, 880, 0, 0, 768, 768, 0, 0], [816, 960, 976, 864, 0, 0, 768, 768, 0, 0], [816, 960, 880, 944, 0, 0, 768, 768, 0, 0], [816, 960, 880, 912, 0, 0, 768, 768, 0, 0], [816, 960, 848, 928, 0, 0, 768, 768, 0, 0], [816, 1008, 1008, 1008, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_072.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_073.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_074.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_075.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_076.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_077.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0002_excludes (r := [816, 960, 848, 928, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed032_079.verified_original_disposition

theorem typed_original_dispositions_32_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock32.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock32.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock32.extract 80 88).toList = [[816, 1008, 1008, 976, 0, 0, 768, 768, 0, 0], [816, 1008, 1008, 880, 0, 0, 768, 768, 0, 0], [816, 1008, 1008, 848, 0, 0, 768, 768, 0, 0], [816, 1008, 976, 976, 0, 0, 768, 768, 0, 0], [816, 1008, 976, 992, 0, 0, 768, 768, 0, 0], [816, 1008, 976, 880, 0, 0, 768, 768, 0, 0], [816, 1008, 976, 848, 0, 0, 768, 768, 0, 0], [816, 1008, 976, 864, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed032_080.verified_original_disposition
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed032_081.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_082.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_083.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst032_084.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_085.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_086.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_087.first_cover order) after

theorem typed_original_dispositions_32_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock32.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock32.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock32.extract 88 96).toList = [[816, 1008, 880, 944, 0, 0, 768, 768, 0, 0], [816, 1008, 880, 912, 0, 0, 768, 768, 0, 0], [816, 1008, 848, 912, 0, 0, 768, 768, 0, 0], [816, 1008, 848, 928, 0, 0, 768, 768, 0, 0], [816, 976, 976, 880, 0, 0, 768, 768, 0, 0], [816, 976, 976, 864, 0, 0, 768, 768, 0, 0], [816, 976, 992, 976, 0, 0, 768, 768, 0, 0], [816, 976, 992, 880, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_088.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_089.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_090.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_091.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_092.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_093.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original032_094.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric032_095.first_cover order) after

#print axioms typed_original_dispositions_32_064
#print axioms typed_original_dispositions_32_072
#print axioms typed_original_dispositions_32_080
#print axioms typed_original_dispositions_32_088
end FiniteTopology.R865TenTargetReplay
