module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors1340
public import FiniteTopologyR865OriginalTenGeometricDonors1084
public import FiniteTopologyR865TenOriginalExceptionalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors1660
public import FiniteTopologyR865OriginalTenGeometricDonors1344
public import FiniteTopologyR865OriginalTenGeometricDonors1528
public import FiniteTopologyR865OriginalTenGeometricDonors1492
public import FiniteTopologyR865OriginalTenGeometricDonors1560
public import FiniteTopologyR865OriginalTenGeometricDonors1380
public import FiniteTopologyR865OriginalTenGeometricDonors0984
public import FiniteTopologyR865OriginalTenGeometricDonors0848
public import FiniteTopologyR865OriginalTenGeometricDonors0344
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors003_109
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0384
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0196
public import FiniteTopologyR865TenOriginalFirstTwoWindow0039
public import FiniteTopologyR865TenOriginalFirstTwoWindow0079
public import FiniteTopologyR865OriginalTenGeometricDonors1472
public import FiniteTopologyR865OriginalTenGeometricDonors0920
public import FiniteTopologyR865OriginalTenGeometricDonors1256
public import FiniteTopologyR865OriginalTenGeometricDonors0752
public import FiniteTopologyR865OriginalTenGeometricDonors0508
public import FiniteTopologyR865OriginalTenGeometricDonors0124
public import FiniteTopologyR865TenOriginalFirstTwoWindow0111
public import FiniteTopologyR865TenOriginalFirstTwoWindow0044
public import FiniteTopologyR865TenOriginalFirstTwoWindow0013
public import FiniteTopologyR865OriginalTenGeometricDonors1384
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0776

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_03_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock03.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock03.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock03.extract 96 104).toList = [[944, 984, 1000, 0, 896, 896, 896, 0, 0, 0], [896, 992, 944, 976, 0, 896, 896, 0, 0, 0], [896, 1008, 1008, 1008, 0, 896, 896, 0, 0, 0], [896, 1008, 1008, 944, 0, 896, 896, 0, 0, 0], [952, 984, 1000, 0, 896, 896, 896, 0, 0, 0], [896, 1008, 944, 976, 0, 896, 896, 0, 0, 0], [896, 896, 992, 992, 992, 0, 896, 0, 0, 0], [1020, 1020, 0, 896, 896, 384, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_096.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_097.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.verified_original_exceptional_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_099.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_100.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_101.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_102.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_103.first_cover order) after

theorem typed_original_dispositions_03_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock03.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock03.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock03.extract 104 112).toList = [[384, 1016, 1016, 0, 896, 896, 384, 0, 0, 0], [384, 384, 1008, 1008, 0, 896, 896, 0, 0, 0], [896, 1016, 1016, 0, 896, 384, 384, 0, 0, 0], [896, 384, 1008, 1008, 0, 896, 384, 0, 0, 0], [896, 384, 384, 992, 992, 0, 896, 0, 0, 0], [784, 784, 1008, 1008, 0, 0, 768, 768, 0, 0], [784, 784, 1008, 992, 0, 0, 768, 768, 0, 0], [784, 784, 992, 992, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_104.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_105.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_106.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_107.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_108.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst003_109.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_110.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_111.excludes order after

theorem typed_original_dispositions_03_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock03.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock03.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock03.extract 112 120).toList = [[800, 800, 768, 992, 992, 0, 0, 768, 0, 0], [800, 800, 768, 992, 960, 0, 0, 768, 0, 0], [800, 800, 768, 960, 960, 0, 0, 768, 0, 0], [1020, 1020, 0, 896, 896, 384, 640, 0, 0, 0], [640, 1016, 1016, 0, 896, 896, 384, 0, 0, 0], [384, 640, 1008, 1008, 0, 896, 896, 0, 0, 0], [896, 1016, 1016, 0, 896, 384, 640, 0, 0, 0], [896, 640, 1008, 1008, 0, 896, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_112.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0039_excludes (r := [800, 800, 768, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0079_excludes (r := [800, 800, 768, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_115.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_116.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_117.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_118.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_119.first_cover order) after

theorem typed_original_dispositions_03_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock03.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock03.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock03.extract 120 128).toList = [[896, 384, 640, 992, 992, 0, 896, 0, 0, 0], [896, 896, 1008, 1008, 0, 384, 640, 0, 0, 0], [800, 800, 288, 992, 992, 0, 0, 768, 0, 0], [800, 800, 288, 992, 960, 0, 0, 768, 0, 0], [800, 800, 288, 960, 960, 0, 0, 768, 0, 0], [136, 1008, 1016, 0, 896, 896, 384, 0, 0, 0], [136, 1016, 1016, 0, 896, 896, 384, 0, 0, 0], [384, 144, 992, 1008, 0, 896, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_120.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_121.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_122.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0111_excludes (r := [800, 800, 288, 992, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0044_excludes (r := [800, 800, 288, 960, 960, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0013_excludes (r := [136, 1008, 1016, 0, 896, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric003_126.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original003_127.excludes order after

#print axioms typed_original_dispositions_03_096
#print axioms typed_original_dispositions_03_104
#print axioms typed_original_dispositions_03_112
#print axioms typed_original_dispositions_03_120
end FiniteTopology.R865TenTargetReplay
