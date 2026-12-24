module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors0632
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0160
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors019_098
public import FiniteTopologyR865OriginalTenGeometricDonors0284
public import FiniteTopologyR865OriginalTenGeometricDonors0076
public import FiniteTopologyR865OriginalTenGeometricDonors0172
public import FiniteTopologyR865TenOriginalFirstTwoWindow0030
public import FiniteTopologyR865OriginalTenGeometricDonors0532
public import FiniteTopologyR865OriginalTenGeometricDonors0376
public import FiniteTopologyR865OriginalTenGeometricDonors0536
public import FiniteTopologyR865TenOriginalFirstTwoWindow0001
public import FiniteTopologyR865OriginalTenGeometricDonors1128
public import FiniteTopologyR865OriginalTenGeometricDonors0024
public import FiniteTopologyR865OriginalTenGeometricDonors0008
public import FiniteTopologyR865TenOriginalFirstTwoWindow0052
public import FiniteTopologyR865TenOriginalFirstTwoWindow0086
public import FiniteTopologyR865TenOriginalFirstTwoWindow0098
public import FiniteTopologyR865TenOriginalFirstTwoWindow0053
public import FiniteTopologyR865TenOriginalFirstTwoWindow0068
public import FiniteTopologyR865OriginalTenImmediateOrdTwo010
public import FiniteTopologyR865OriginalTenGeometricDonors1068
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup1160

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_19_096 {row : Rows} (listed : row ∈ originalTallTenRosterBlock19.extract 96 104) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock19.extract 96 104).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock19.extract 96 104).toList = [[312, 984, 1000, 0, 0, 0, 768, 768, 0, 0], [312, 984, 992, 0, 0, 0, 768, 768, 0, 0], [368, 768, 1008, 1008, 0, 0, 0, 768, 0, 0], [368, 768, 1008, 944, 0, 0, 0, 768, 0, 0], [368, 768, 1008, 912, 0, 0, 0, 768, 0, 0], [368, 768, 944, 976, 0, 0, 0, 768, 0, 0], [368, 768, 944, 960, 0, 0, 0, 768, 0, 0], [408, 992, 1016, 0, 0, 640, 768, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_096.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original019_097.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst019_098.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_099.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_100.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_101.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0030_excludes (r := [368, 768, 944, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_103.first_cover order) after

theorem typed_original_dispositions_19_104 {row : Rows} (listed : row ∈ originalTallTenRosterBlock19.extract 104 112) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock19.extract 104 112).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock19.extract 104 112).toList = [[408, 1016, 1016, 0, 0, 640, 768, 0, 0, 0], [408, 1016, 1000, 0, 0, 640, 768, 0, 0, 0], [408, 1000, 1008, 0, 0, 640, 768, 0, 0, 0], [368, 528, 1008, 1008, 0, 0, 0, 768, 0, 0], [368, 528, 1008, 944, 0, 0, 0, 768, 0, 0], [368, 528, 1008, 912, 0, 0, 0, 768, 0, 0], [368, 528, 1008, 992, 0, 0, 0, 768, 0, 0], [368, 528, 1008, 928, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_104.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_105.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0001_excludes (r := [408, 1000, 1008, 0, 0, 640, 768, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_107.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_108.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_109.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_110.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_111.first_cover order) after

theorem typed_original_dispositions_19_112 {row : Rows} (listed : row ∈ originalTallTenRosterBlock19.extract 112 120) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock19.extract 112 120).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock19.extract 112 120).toList = [[368, 528, 944, 976, 0, 0, 0, 768, 0, 0], [368, 528, 944, 992, 0, 0, 0, 768, 0, 0], [368, 528, 944, 960, 0, 0, 0, 768, 0, 0], [368, 528, 912, 992, 0, 0, 0, 768, 0, 0], [368, 528, 992, 992, 0, 0, 0, 768, 0, 0], [368, 528, 992, 928, 0, 0, 0, 768, 0, 0], [368, 528, 928, 960, 0, 0, 0, 768, 0, 0], [1016, 1000, 1008, 480, 544, 0, 0, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0052_excludes (r := [368, 528, 944, 976, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0086_excludes (r := [368, 528, 944, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0030_excludes (r := [368, 528, 944, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0098_excludes (r := [368, 528, 912, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0053_excludes (r := [368, 528, 992, 992, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0068_excludes (r := [368, 528, 992, 928, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo010_excludes (r := [368, 528, 928, 960, 0, 0, 0, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric019_119.first_cover order) after

theorem typed_original_dispositions_19_120 {row : Rows} (listed : row ∈ originalTallTenRosterBlock19.extract 120 128) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock19.extract 120 128).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock19.extract 120 128).toList = [[1020, 1020, 896, 384, 640, 384, 384, 0, 0, 0], [384, 1016, 1016, 896, 384, 640, 384, 0, 0, 0], [384, 384, 1008, 1008, 896, 384, 640, 0, 0, 0], [640, 1016, 1016, 896, 384, 384, 384, 0, 0, 0], [640, 384, 1008, 1008, 896, 384, 384, 0, 0, 0], [640, 384, 384, 992, 992, 896, 384, 0, 0, 0], [384, 384, 384, 992, 992, 896, 640, 0, 0, 0], [896, 1016, 1016, 384, 640, 384, 384, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo010_excludes (r := [1020, 1020, 896, 384, 640, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo010_excludes (r := [384, 1016, 1016, 896, 384, 640, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo010_excludes (r := [384, 384, 1008, 1008, 896, 384, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo010_excludes (r := [640, 1016, 1016, 896, 384, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo010_excludes (r := [640, 384, 1008, 1008, 896, 384, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo010_excludes (r := [640, 384, 384, 992, 992, 896, 384, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo010_excludes (r := [384, 384, 384, 992, 992, 896, 640, 0, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original019_127.excludes order after

#print axioms typed_original_dispositions_19_096
#print axioms typed_original_dispositions_19_104
#print axioms typed_original_dispositions_19_112
#print axioms typed_original_dispositions_19_120
end FiniteTopology.R865TenTargetReplay
