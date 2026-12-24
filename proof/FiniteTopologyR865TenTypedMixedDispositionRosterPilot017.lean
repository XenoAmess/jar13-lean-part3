module

public import FiniteTopologyR865TallTargetFullOriginalRoster
public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenSplitMixed017_001Terminal
public import FiniteTopologyR865OriginalTenGeometricDonors0020
public import FiniteTopologyR865OriginalTenGeometricDonors0580
public import FiniteTopologyR865OriginalTenGeometricDonors0864
public import FiniteTopologyR865OriginalTenGeometricDonors0940
public import FiniteTopologyR865OriginalTenGeometricDonors0944
public import FiniteTopologyR865OriginalTenGeometricDonors1116

public section
namespace FiniteTopology.R865TenTargetReplay

open R865TenTargetGeometry

theorem all_dispositions_of_original_roster_017_at_0 {row : Rows}
    (listed : row ∈ originalTallTenRosterBlock17.extract 0 8) :
    VerifiedTenSurvivorDisposition row := by
  have onList : row ∈ (originalTallTenRosterBlock17.extract 0 8).toList :=
    Array.mem_toList_iff.mpr listed
  have aligned : (originalTallTenRosterBlock17.extract 0 8).toList =
      [[960, 192, 1008, 1008, 0, 960, 0, 0, 0, 0], [816, 816, 1008, 1008, 0, 0, 0, 768, 0, 0], [816, 816, 1008, 976, 0, 0, 0, 768, 0, 0], [816, 816, 1008, 960, 0, 0, 0, 768, 0, 0], [816, 816, 976, 976, 0, 0, 0, 768, 0, 0], [816, 816, 976, 992, 0, 0, 0, 768, 0, 0], [816, 816, 976, 960, 0, 0, 0, 768, 0, 0], [816, 816, 960, 960, 0, 0, 0, 768, 0, 0]] := by decide +kernel
  rw [aligned] at onList
  simp only [List.mem_cons, List.not_mem_nil, or_false] at onList
  rcases onList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .of_first_cover R865TenClosedImage.Geometric017_000.first_cover
  · exact .mixed SplitMixed017_001.originalOrder SplitMixed017_001.relabelChecked SplitMixed017_001.denies_at_legacy_labels
  · exact .of_first_cover R865TenClosedImage.Geometric017_002.first_cover
  · exact .of_first_cover R865TenClosedImage.Geometric017_003.first_cover
  · exact .of_first_cover R865TenClosedImage.Geometric017_004.first_cover
  · exact .of_first_cover R865TenClosedImage.Geometric017_005.first_cover
  · exact .of_first_cover R865TenClosedImage.Geometric017_006.first_cover
  · exact .of_first_cover R865TenClosedImage.Geometric017_007.first_cover

#print axioms all_dispositions_of_original_roster_017_at_0

end FiniteTopology.R865TenTargetReplay
