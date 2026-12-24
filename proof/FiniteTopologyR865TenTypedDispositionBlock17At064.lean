module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors0948
public import FiniteTopologyR865OriginalTenGeometricDonors0868
public import FiniteTopologyR865OriginalTenGeometricDonors0056
public import FiniteTopologyR865OriginalTenGeometricDonors1124
public import FiniteTopologyR865TenOriginalFirstTwoWindow0051
public import FiniteTopologyR865TenOriginalFirstTwoWindow0120
public import FiniteTopologyR865TenOriginalFirstTwoWindow0027
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1044
public import FiniteTopologyR865OriginalTenGeometricDonors0828
public import FiniteTopologyR865OriginalTenGeometricDonors0532
public import FiniteTopologyR865TenSplitMixed017_076Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors0156
public import FiniteTopologyR865OriginalTenGeometricDonors0820
public import FiniteTopologyR865OriginalTenGeometricDonors0060
public import FiniteTopologyR865OriginalTenGeometricDonors0160
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1304
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors017_086
public import FiniteTopologyR865OriginalTenGeometricDonors1012
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors010_039
public import FiniteTopologyR865OriginalTenGeometricDonors0320
public import FiniteTopologyR865OriginalTenGeometricDonors1556
public import FiniteTopologyR865OriginalTenGeometricDonors1248
public import FiniteTopologyR865OriginalTenGeometricDonors0672
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors019_098
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors011_046

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_17_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock17.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock17.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock17.extract 64 72).toList = [[816, 368, 944, 960, 0, 0, 0, 768, 0, 0], [816, 368, 976, 976, 0, 0, 0, 768, 0, 0], [816, 368, 976, 912, 0, 0, 0, 768, 0, 0], [816, 368, 976, 992, 0, 0, 0, 768, 0, 0], [816, 368, 976, 928, 0, 0, 0, 768, 0, 0], [816, 368, 976, 960, 0, 0, 0, 768, 0, 0], [816, 368, 912, 960, 0, 0, 0, 768, 0, 0], [816, 368, 960, 960, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_064.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_065.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_066.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_067.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_068.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_069.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0051_excludes (r := [816, 368, 912, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0120_excludes (r := [816, 368, 960, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_17_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock17.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock17.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock17.extract 72 80).toList = [[1020, 1020, 480, 736, 768, 0, 0, 0, 0, 0], [768, 1016, 1016, 480, 736, 0, 0, 0, 0, 0], [736, 1016, 1016, 480, 768, 0, 0, 0, 0, 0], [464, 528, 1008, 1008, 0, 960, 0, 0, 0, 0], [368, 624, 1008, 1008, 0, 0, 0, 768, 0, 0], [368, 624, 1008, 944, 0, 0, 0, 768, 0, 0], [368, 624, 1008, 912, 0, 0, 0, 768, 0, 0], [368, 624, 944, 944, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0027_excludes (r := [1020, 1020, 480, 736, 768, 0, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original017_073.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_074.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_075.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed017_076.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_077.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_078.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_079.first_cover order) after

theorem typed_original_dispositions_17_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock17.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock17.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock17.extract 80 88).toList = [[368, 624, 944, 976, 0, 0, 0, 768, 0, 0], [368, 624, 944, 912, 0, 0, 0, 768, 0, 0], [368, 624, 944, 960, 0, 0, 0, 768, 0, 0], [368, 624, 912, 912, 0, 0, 0, 768, 0, 0], [368, 624, 912, 928, 0, 0, 0, 768, 0, 0], [1016, 1000, 1008, 480, 736, 0, 0, 0, 0, 0], [904, 1016, 1016, 0, 0, 896, 896, 0, 0, 0], [904, 1016, 1008, 0, 0, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_080.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_081.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_082.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0051_excludes (r := [368, 624, 912, 912, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_084.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original017_085.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst017_086.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_087.first_cover order) after

theorem typed_original_dispositions_17_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock17.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock17.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock17.extract 88 96).toList = [[912, 896, 1008, 1008, 0, 0, 896, 0, 0, 0], [912, 896, 1008, 992, 0, 0, 896, 0, 0, 0], [1020, 1020, 0, 960, 448, 704, 0, 0, 0, 0], [704, 1016, 1016, 0, 960, 448, 0, 0, 0, 0], [448, 704, 1008, 1008, 0, 960, 0, 0, 0, 0], [960, 1016, 1016, 0, 448, 704, 0, 0, 0, 0], [912, 400, 1008, 1008, 0, 0, 896, 0, 0, 0], [912, 400, 1008, 992, 0, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst017_088.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_089.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_090.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_091.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_092.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst017_093.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst017_094.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric017_095.first_cover order) after

#print axioms typed_original_dispositions_17_064
#print axioms typed_original_dispositions_17_072
#print axioms typed_original_dispositions_17_080
#print axioms typed_original_dispositions_17_088
end FiniteTopology.R865TenTargetReplay
