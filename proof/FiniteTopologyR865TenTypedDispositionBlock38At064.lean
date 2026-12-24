module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors1552
public import FiniteTopologyR865OriginalTenGeometricDonors1044
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0092
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0148
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0152

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_38_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock38.extract 64 69) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock38.extract 64 69).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock38.extract 64 69).toList = [[960, 1016, 1016, 0, 768, 960, 0, 768, 0, 0], [768, 960, 1008, 1008, 0, 960, 0, 768, 0, 0], [768, 928, 960, 928, 960, 0, 0, 768, 0, 0], [848, 864, 912, 928, 0, 0, 768, 768, 0, 0], [848, 928, 848, 928, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_064.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric038_065.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_066.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_067.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original038_068.excludes order after

#print axioms typed_original_dispositions_38_064
end FiniteTopology.R865TenTargetReplay
