module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865OriginalTenGeometricDonors0852
public import FiniteTopologyR865OriginalTenGeometricDonors0668
public import FiniteTopologyR865OriginalTenGeometricDonors0348
public import FiniteTopologyR865OriginalTenGeometricDonors0484
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0824
public import FiniteTopologyR865OriginalTenImmediateOrdTwo003
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors019_098
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0816
public import FiniteTopologyR865OriginalTenGeometricDonors0828
public import FiniteTopologyR865TenOriginalFirstTwoWindow0003
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0568
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0328
public import FiniteTopologyR865TenConcreteRelabelledFirstCoverDonors003_065
public import FiniteTopologyR865OriginalTenGeometricDonors1628
public import FiniteTopologyR865OriginalTenGeometricDonors0756
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0740
public import FiniteTopologyR865OriginalTenGeometricDonors1532
public import FiniteTopologyR865OriginalTenGeometricDonors0760
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0444
public import FiniteTopologyR865OriginalTenGeometricDonors0600
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0360
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0388
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0136
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0488
public import FiniteTopologyR865TenOriginalFirstCoverClosedImageGroup0424

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_05_064 {row : Rows} (listed : row ∈ originalTallTenRosterBlock05.extract 64 72) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock05.extract 64 72).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock05.extract 64 72).toList = [[1016, 1000, 848, 192, 768, 192, 0, 0, 0, 0], [192, 1008, 1008, 976, 192, 768, 0, 0, 0, 0], [192, 1008, 976, 992, 192, 768, 0, 0, 0, 0], [192, 1008, 976, 864, 192, 768, 0, 0, 0, 0], [984, 1008, 1000, 192, 768, 192, 0, 0, 0, 0], [48, 960, 960, 1008, 0, 0, 768, 768, 0, 0], [48, 960, 960, 880, 0, 0, 768, 768, 0, 0], [48, 960, 1008, 1008, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_064.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_065.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_066.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_067.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_068.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo003_excludes (r := [48, 960, 960, 1008, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo003_excludes (r := [48, 960, 960, 880, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst005_071.first_cover_on_original order) after

theorem typed_original_dispositions_05_072 {row : Rows} (listed : row ∈ originalTallTenRosterBlock05.extract 72 80) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock05.extract 72 80).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock05.extract 72 80).toList = [[48, 960, 1008, 976, 0, 0, 768, 768, 0, 0], [48, 960, 1008, 880, 0, 0, 768, 768, 0, 0], [48, 960, 1008, 848, 0, 0, 768, 768, 0, 0], [48, 960, 976, 992, 0, 0, 768, 768, 0, 0], [48, 960, 976, 880, 0, 0, 768, 768, 0, 0], [48, 960, 976, 864, 0, 0, 768, 768, 0, 0], [48, 960, 880, 944, 0, 0, 768, 768, 0, 0], [48, 960, 880, 912, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_072.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_073.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.originalTenFirstTwoWindow0003_excludes (r := [48, 960, 1008, 848, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo003_excludes (r := [48, 960, 976, 992, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_076.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo003_excludes (r := [48, 960, 976, 864, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_078.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo003_excludes (r := [48, 960, 880, 912, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after

theorem typed_original_dispositions_05_080 {row : Rows} (listed : row ∈ originalTallTenRosterBlock05.extract 80 88) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock05.extract 80 88).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock05.extract 80 88).toList = [[48, 960, 848, 928, 0, 0, 768, 768, 0, 0], [48, 1008, 1008, 1008, 0, 0, 768, 768, 0, 0], [48, 1008, 1008, 976, 0, 0, 768, 768, 0, 0], [48, 1008, 1008, 880, 0, 0, 768, 768, 0, 0], [48, 1008, 1008, 848, 0, 0, 768, 768, 0, 0], [48, 1008, 976, 976, 0, 0, 768, 768, 0, 0], [48, 1008, 976, 992, 0, 0, 768, 768, 0, 0], [48, 1008, 976, 880, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo003_excludes (r := [48, 960, 848, 928, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.RelabelledFirst005_081.first_cover_on_original order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_082.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_083.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_084.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_085.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_086.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_087.first_cover order) after

theorem typed_original_dispositions_05_088 {row : Rows} (listed : row ∈ originalTallTenRosterBlock05.extract 88 96) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock05.extract 88 96).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock05.extract 88 96).toList = [[48, 1008, 976, 848, 0, 0, 768, 768, 0, 0], [48, 1008, 976, 864, 0, 0, 768, 768, 0, 0], [48, 1008, 880, 944, 0, 0, 768, 768, 0, 0], [48, 1008, 880, 912, 0, 0, 768, 768, 0, 0], [48, 1008, 848, 912, 0, 0, 768, 768, 0, 0], [48, 1008, 848, 928, 0, 0, 768, 768, 0, 0], [48, 976, 976, 880, 0, 0, 768, 768, 0, 0], [48, 976, 976, 864, 0, 0, 768, 768, 0, 0]] := by
    decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_088.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact excludes_depth_two order (FiniteTopology.R865TenClosedImage.Geometric005_089.first_cover order) after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_090.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_091.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenTargetReplay.tenOldOrdTwo003_excludes (r := [48, 1008, 848, 912, 0, 0, 768, 768, 0, 0]) (by decide +kernel) order floor after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_093.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_094.excludes order after
  · apply VerifiedTenSurvivorDisposition.profile
    intro order b floor after
    exact FiniteTopology.R865TenClosedImage.Original005_095.excludes order after

#print axioms typed_original_dispositions_05_064
#print axioms typed_original_dispositions_05_072
#print axioms typed_original_dispositions_05_080
#print axioms typed_original_dispositions_05_088
end FiniteTopology.R865TenTargetReplay
