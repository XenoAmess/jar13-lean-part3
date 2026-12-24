module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenImmediateOrdTwo021
public import FiniteTopologyR865OriginalTenGeometricDonors0904
public import FiniteTopologyR865OriginalTenGeometricDonors0560
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0216
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors023_058
public import FiniteTopologyR865OriginalTenGeometricDonors0660
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0204
public import FiniteTopologyR865OriginalTenGeometricDonors1152
public import FiniteTopologyR865OriginalTenGeometricDonors0092
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0016
public import FiniteTopologyR865OriginalTenGeometricDonors0016
public import FiniteTopologyR865OriginalTenGeometricDonors0212
public import FiniteTopologyR865OriginalTenGeometricDonors0120
public import FiniteTopologyR865OriginalTenGeometricDonors1032
public import FiniteTopologyR865OriginalTenGeometricDonors0564
public import FiniteTopologyR865TenOriginalFirstTwoWindow0002
public import FiniteTopologyR865OriginalTenGeometricDonors0480
public import FiniteTopologyR865OriginalTenGeometricDonors1372
public import FiniteTopologyR865OriginalTenGeometricDonors0216
public import FiniteTopologyR865TenOriginalFirstTwoWindow0089

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_33_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock33.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock33.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock33.extract 64 72).toList = [[192, 192, 1008, 1008, 960, 768, 0, 0, 0, 0], [960, 1016, 1016, 192, 768, 192, 0, 0, 0, 0], [960, 192, 1008, 1008, 192, 768, 0, 0, 0, 0], [816, 48, 960, 960, 0, 0, 768, 768, 0, 0], [816, 48, 960, 1008, 0, 0, 768, 768, 0, 0], [816, 48, 960, 976, 0, 0, 768, 768, 0, 0], [816, 48, 1008, 1008, 0, 0, 768, 768, 0, 0], [816, 48, 1008, 976, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo021_excludes (r := [192, 192, 1008, 1008, 960, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_065.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_066.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo021_excludes (r := [816, 48, 960, 960, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_068.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original033_069.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst033_070.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_071.first_cover order) after

theorem typed_original_dispositions_33_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock33.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock33.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock33.extract 72 80).toList = [[816, 48, 976, 976, 0, 0, 768, 768, 0, 0], [816, 48, 976, 992, 0, 0, 768, 768, 0, 0], [864, 96, 768, 992, 992, 0, 0, 768, 0, 0], [864, 96, 768, 992, 928, 0, 0, 768, 0, 0], [864, 96, 768, 928, 928, 0, 0, 768, 0, 0], [864, 96, 768, 928, 960, 0, 0, 768, 0, 0], [864, 96, 96, 992, 992, 0, 0, 768, 0, 0], [864, 96, 96, 992, 928, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original033_072.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_073.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_074.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_075.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original033_076.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_077.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_078.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_079.first_cover order) after

theorem typed_original_dispositions_33_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock33.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock33.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock33.extract 80 88).toList = [[864, 96, 96, 928, 928, 0, 0, 768, 0, 0], [864, 96, 96, 928, 960, 0, 0, 768, 0, 0], [1020, 1020, 960, 192, 768, 320, 0, 0, 0, 0], [320, 1016, 1016, 960, 192, 768, 0, 0, 0, 0], [768, 1016, 1016, 960, 192, 320, 0, 0, 0, 0], [768, 320, 1008, 1008, 960, 192, 0, 0, 0, 0], [192, 768, 1008, 1008, 960, 320, 0, 0, 0, 0], [960, 1016, 1016, 192, 768, 320, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original033_080.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_081.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo021_excludes (r := [1020, 1020, 960, 192, 768, 320, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo021_excludes (r := [320, 1016, 1016, 960, 192, 768, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo021_excludes (r := [768, 1016, 1016, 960, 192, 320, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo021_excludes (r := [768, 320, 1008, 1008, 960, 192, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo021_excludes (r := [192, 768, 1008, 1008, 960, 320, 0, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_087.first_cover order) after

theorem typed_original_dispositions_33_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock33.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock33.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock33.extract 88 96).toList = [[960, 320, 1008, 1008, 192, 768, 0, 0, 0, 0], [912, 528, 992, 992, 0, 384, 640, 0, 0, 0], [912, 528, 992, 1008, 0, 384, 640, 0, 0, 0], [912, 528, 1008, 1008, 0, 384, 640, 0, 0, 0], [864, 96, 288, 992, 992, 0, 0, 768, 0, 0], [864, 96, 288, 992, 928, 0, 0, 768, 0, 0], [864, 96, 288, 992, 960, 0, 0, 768, 0, 0], [864, 96, 288, 928, 928, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_088.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0002_excludes (r := [912, 528, 992, 992, 0, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_090.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_091.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_092.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_093.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric033_094.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0089_excludes (r := [864, 96, 288, 928, 928, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_33_064
#print axioms typed_original_dispositions_33_072
#print axioms typed_original_dispositions_33_080
#print axioms typed_original_dispositions_33_088
end FiniteTopology.R865TenTargetReplay
