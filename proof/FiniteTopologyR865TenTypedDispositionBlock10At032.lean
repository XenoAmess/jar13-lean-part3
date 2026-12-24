module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors1520
public import FiniteTopologyR865OriginalTenGeometricDonors0764
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors010_034
public import FiniteTopologyR865TenSplitMixed010_035Terminal
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors007_062
public import FiniteTopologyR865OriginalTenGeometricDonors0996
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors009_126
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors010_039
public import FiniteTopologyR865OriginalTenGeometricDonors0432
public import FiniteTopologyR865OriginalTenGeometricDonors0856
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors010_044
public import FiniteTopologyR865OriginalTenGeometricDonors0352
public import FiniteTopologyR865OriginalTenGeometricDonors0252
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors028_075
public import FiniteTopologyR865OriginalTenGeometricDonors0768
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors011_046
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors031_079
public import FiniteTopologyR865OriginalTenGeometricDonors0140
public import FiniteTopologyR865TenSplitMixed010_055Terminal
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors010_025
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors010_057
public import FiniteTopologyR865OriginalTenGeometricDonors0144
public import FiniteTopologyR865OriginalTenGeometricDonors0040

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_10_032 {row : Rows} (listed : row ∈ originalTallTenRosterBlock10.extract 32 40) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock10.extract 32 40).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock10.extract 32 40).toList = [[1016, 1016, 1008, 992, 480, 0, 0, 0, 0, 0], [976, 1008, 1008, 1008, 0, 960, 0, 0, 0, 0], [920, 992, 1016, 0, 0, 896, 896, 0, 0, 0], [920, 1016, 1016, 0, 0, 896, 896, 0, 0, 0], [920, 1016, 1000, 0, 0, 896, 896, 0, 0, 0], [920, 1000, 1008, 0, 0, 896, 896, 0, 0, 0], [944, 896, 1008, 1008, 0, 0, 896, 0, 0, 0], [944, 896, 1008, 976, 0, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_032.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_033.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_034.first_cover_on_original order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed010_035.verified_original_disposition
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_036.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_037.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_038.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_039.first_cover_on_original order) after

theorem typed_original_dispositions_10_040 {row : Rows} (listed : row ∈ originalTallTenRosterBlock10.extract 40 48) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock10.extract 40 48).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock10.extract 40 48).toList = [[944, 896, 976, 992, 0, 0, 896, 0, 0, 0], [968, 1008, 1016, 0, 448, 704, 0, 0, 0, 0], [968, 1016, 1016, 0, 448, 704, 0, 0, 0, 0], [944, 400, 1008, 1008, 0, 0, 896, 0, 0, 0], [944, 400, 1008, 976, 0, 0, 896, 0, 0, 0], [944, 400, 1008, 992, 0, 0, 896, 0, 0, 0], [944, 400, 976, 992, 0, 0, 896, 0, 0, 0], [944, 400, 992, 992, 0, 0, 896, 0, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_040.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_041.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_042.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_043.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_044.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_045.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_046.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_047.first_cover order) after

theorem typed_original_dispositions_10_048 {row : Rows} (listed : row ∈ originalTallTenRosterBlock10.extract 48 56) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock10.extract 48 56).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock10.extract 48 56).toList = [[920, 992, 1016, 0, 0, 896, 384, 0, 0, 0], [920, 1016, 1016, 0, 0, 896, 384, 0, 0, 0], [920, 1016, 1000, 0, 0, 896, 384, 0, 0, 0], [920, 1000, 1008, 0, 0, 896, 384, 0, 0, 0], [944, 384, 1008, 1008, 0, 0, 896, 0, 0, 0], [944, 384, 1008, 976, 0, 0, 896, 0, 0, 0], [944, 384, 976, 992, 0, 0, 896, 0, 0, 0], [880, 784, 1008, 1008, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_048.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_049.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_050.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_051.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_052.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_053.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_054.first_cover order) after
  · exact FiniteTopology.R865TenTargetReplay.SplitMixed010_055.verified_original_disposition

theorem typed_original_dispositions_10_056 {row : Rows} (listed : row ∈ originalTallTenRosterBlock10.extract 56 64) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock10.extract 56 64).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock10.extract 56 64).toList = [[880, 784, 1008, 944, 0, 0, 0, 768, 0, 0], [880, 784, 1008, 912, 0, 0, 0, 768, 0, 0], [880, 784, 1008, 992, 0, 0, 0, 768, 0, 0], [880, 784, 1008, 928, 0, 0, 0, 768, 0, 0], [880, 784, 944, 976, 0, 0, 0, 768, 0, 0], [880, 784, 944, 992, 0, 0, 0, 768, 0, 0], [880, 784, 944, 960, 0, 0, 0, 768, 0, 0], [880, 784, 912, 992, 0, 0, 0, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_056.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_057.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst010_058.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_059.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_060.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_061.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_062.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric010_063.first_cover order) after

#print axioms typed_original_dispositions_10_032
#print axioms typed_original_dispositions_10_040
#print axioms typed_original_dispositions_10_048
#print axioms typed_original_dispositions_10_056
end FiniteTopology.R865TenTargetReplay
