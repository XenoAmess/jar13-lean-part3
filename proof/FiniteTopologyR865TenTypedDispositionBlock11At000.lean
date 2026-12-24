module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors0224
public import FiniteTopologyR865OriginalTenGeometricDonors0608
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors011_002
public import FiniteTopologyR865OriginalTenGeometricDonors0668
public import FiniteTopologyR865OriginalTenGeometricDonors0576
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors011_005
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors010_057
public import FiniteTopologyR865OriginalTenGeometricDonors0048
public import FiniteTopologyR865OriginalTenGeometricDonors0256
public import FiniteTopologyR865OriginalTenGeometricDonors0100
public import FiniteTopologyR865OriginalTenGeometricDonors0000
public import FiniteTopologyR865OriginalTenGeometricDonors0016
public import FiniteTopologyR865TenOriginalFirstTwoWindow0000
public import FiniteTopologyR865OriginalTenGeometricDonors0692
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors009_087
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors011_020
public import FiniteTopologyR865OriginalTenGeometricDonors0152
public import FiniteTopologyR865OriginalTenGeometricDonors0820
public import FiniteTopologyR865OriginalTenGeometricDonors0020
public import FiniteTopologyR865OriginalTenGeometricDonors0052

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_11_000 {row : Rows} (listed : row ∈ originalTallTenRosterBlock11.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock11.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock11.extract 0 8).toList = [[880, 768, 944, 960, 0, 0, 0, 768, 0, 0], [920, 992, 1016, 0, 0, 384, 640, 0, 0, 0], [920, 1016, 1016, 0, 0, 384, 640, 0, 0, 0], [920, 1016, 1000, 0, 0, 384, 640, 0, 0, 0], [920, 1000, 1008, 0, 0, 384, 640, 0, 0, 0], [880, 272, 1008, 1008, 0, 0, 0, 768, 0, 0], [880, 272, 1008, 944, 0, 0, 0, 768, 0, 0], [880, 272, 1008, 912, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_000.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_001.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst011_002.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_003.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_004.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst011_005.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst011_006.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_007.first_cover order) after

theorem typed_original_dispositions_11_008 {row : Rows} (listed : row ∈ originalTallTenRosterBlock11.extract 8 16) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock11.extract 8 16).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock11.extract 8 16).toList = [[880, 272, 1008, 992, 0, 0, 0, 768, 0, 0], [880, 272, 1008, 928, 0, 0, 0, 768, 0, 0], [880, 272, 944, 976, 0, 0, 0, 768, 0, 0], [880, 272, 944, 992, 0, 0, 0, 768, 0, 0], [880, 272, 944, 960, 0, 0, 0, 768, 0, 0], [880, 272, 912, 992, 0, 0, 0, 768, 0, 0], [880, 272, 992, 992, 0, 0, 0, 768, 0, 0], [880, 272, 992, 928, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst011_008.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_009.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_010.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_011.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_012.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_013.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_014.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_015.first_cover order) after

theorem typed_original_dispositions_11_016 {row : Rows} (listed : row ∈ originalTallTenRosterBlock11.extract 16 24) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock11.extract 16 24).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock11.extract 16 24).toList = [[880, 272, 928, 960, 0, 0, 0, 768, 0, 0], [968, 1008, 1016, 0, 192, 768, 0, 0, 0, 0], [968, 1016, 1016, 0, 192, 768, 0, 0, 0, 0], [880, 48, 1008, 1008, 0, 0, 0, 768, 0, 0], [880, 48, 1008, 944, 0, 0, 0, 768, 0, 0], [880, 48, 1008, 976, 0, 0, 0, 768, 0, 0], [880, 48, 1008, 912, 0, 0, 0, 768, 0, 0], [880, 48, 1008, 960, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0000_excludes (r := [880, 272, 928, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_017.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst011_018.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst011_019.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst011_020.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst011_021.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_022.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_023.first_cover order) after

theorem typed_original_dispositions_11_024 {row : Rows} (listed : row ∈ originalTallTenRosterBlock11.extract 24 32) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock11.extract 24 32).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock11.extract 24 32).toList = [[880, 48, 944, 976, 0, 0, 0, 768, 0, 0], [880, 48, 944, 960, 0, 0, 0, 768, 0, 0], [880, 48, 976, 976, 0, 0, 0, 768, 0, 0], [880, 48, 976, 912, 0, 0, 0, 768, 0, 0], [880, 48, 976, 992, 0, 0, 0, 768, 0, 0], [880, 48, 976, 928, 0, 0, 0, 768, 0, 0], [880, 48, 976, 960, 0, 0, 0, 768, 0, 0], [880, 48, 912, 960, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_024.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_025.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_026.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_027.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_028.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_029.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric011_030.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0000_excludes (r := [880, 48, 912, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after

#print axioms typed_original_dispositions_11_000
#print axioms typed_original_dispositions_11_008
#print axioms typed_original_dispositions_11_016
#print axioms typed_original_dispositions_11_024
end FiniteTopology.R865TenTargetReplay
