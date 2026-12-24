module

public import FiniteTopologyR865ElevenRoof5OriginalPaddingSeed0
public import FiniteTopologyR865ElevenRoof5OriginalPaddingSeed1
public import FiniteTopologyR865ElevenRoof5OriginalMarkedWindow00To04
public import FiniteTopologyR865ElevenRoof5OriginalMarkedWindow04To08
public import FiniteTopologyR865ElevenRoof5OriginalMarkedWindow08To12
public import FiniteTopologyR865ElevenRoof5OriginalMarkedWindow12To16
public import FiniteTopologyR865ElevenRoof5OriginalMarkedWindow16To20
public import FiniteTopologyR865ElevenRoof5OriginalMarkedWindow20To24
public import FiniteTopologyR865ElevenRoof5OriginalMarkedWindow24To28
public import FiniteTopologyR865ElevenRoof5OriginalMarkedWindow28To32
public import FiniteTopologyR865ElevenRoof5OriginalMarkedWindow32To36
public import FiniteTopologyR865ElevenRoof5OriginalMarkedWindow36To40
public import FiniteTopologyR865ElevenRoof5OriginalMarkedWindow40To44
public import FiniteTopologyR865ElevenRoof5OriginalMarkedWindow44To48
public import FiniteTopologyR865ElevenRoof5OriginalMarkedWindow48To52
public import FiniteTopologyR865ElevenRoof5OriginalMarkedWindow52To56
public import FiniteTopologyR865ElevenRoof5OriginalMarkedWindow56To59
public import FiniteTopologyR865CensusExtractMembership

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof5MaximalOrdinaryThreePadding00

open Topology ThirteenExceptionalTenCoreMarkCheck
set_option maxRecDepth 120000
set_option maxHeartbeats 0


private theorem strictPadding : rows1.all (orderCheck 12) = true := by
  rw [← Array.all_toList]
  decide +kernel

private theorem checked : checkBeatRowStage 11 seeds rows1 certificates = true := by
  refine Bool.and_eq_true_iff.mpr ⟨strictPadding, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by simp only [countSeeds, countPaddingCertificates, beq_self_eq_true], ?_⟩
  refine Array.all_eq_true'.mpr ?_
  intro index registered
  have within : index < seeds.size := Array.mem_range.mp registered
  have certified : index < certificates.size := by simpa only [countSeeds, countPaddingCertificates] using within
  rw [Array.getElem?_eq_getElem within, Array.getElem?_eq_getElem certified]
  have bounds : index = 0 ∨ index = 1 := by rw [countSeeds] at within; omega
  rcases bounds with rfl | rfl
  · exact originalPaddingSeed0
  · exact originalPaddingSeed1

theorem stages : CheckedBeatRowStages 11 seeds 1 rows1 :=
  .append .done certificates checked

theorem seedsChecked : seeds.all (markedCutCheck 11 markedRows) = true := by
  rw [← Array.all_toList]
  decide +kernel

theorem rows1Checked : rows1.all (markedCutCheck 12 markedRows) = true := by
  apply Array.all_eq_true'.mpr
  intro row listed
  obtain ⟨index, bound, aligned⟩ := Array.mem_iff_getElem.mp listed
  have endOfBank : index < 59 := by simpa only [countPaddingRows] using bound
  by_cases before4 : index < 4
  · exact Array.all_eq_true'.mp originalMarkedPadding00To04 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 0) (stop := 4) (by omega) (by omega))
  by_cases before8 : index < 8
  · exact Array.all_eq_true'.mp originalMarkedPadding04To08 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 4) (stop := 8) (by omega) (by omega))
  by_cases before12 : index < 12
  · exact Array.all_eq_true'.mp originalMarkedPadding08To12 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 8) (stop := 12) (by omega) (by omega))
  by_cases before16 : index < 16
  · exact Array.all_eq_true'.mp originalMarkedPadding12To16 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 12) (stop := 16) (by omega) (by omega))
  by_cases before20 : index < 20
  · exact Array.all_eq_true'.mp originalMarkedPadding16To20 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 16) (stop := 20) (by omega) (by omega))
  by_cases before24 : index < 24
  · exact Array.all_eq_true'.mp originalMarkedPadding20To24 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 20) (stop := 24) (by omega) (by omega))
  by_cases before28 : index < 28
  · exact Array.all_eq_true'.mp originalMarkedPadding24To28 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 24) (stop := 28) (by omega) (by omega))
  by_cases before32 : index < 32
  · exact Array.all_eq_true'.mp originalMarkedPadding28To32 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 28) (stop := 32) (by omega) (by omega))
  by_cases before36 : index < 36
  · exact Array.all_eq_true'.mp originalMarkedPadding32To36 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 32) (stop := 36) (by omega) (by omega))
  by_cases before40 : index < 40
  · exact Array.all_eq_true'.mp originalMarkedPadding36To40 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 36) (stop := 40) (by omega) (by omega))
  by_cases before44 : index < 44
  · exact Array.all_eq_true'.mp originalMarkedPadding40To44 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 40) (stop := 44) (by omega) (by omega))
  by_cases before48 : index < 48
  · exact Array.all_eq_true'.mp originalMarkedPadding44To48 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 44) (stop := 48) (by omega) (by omega))
  by_cases before52 : index < 52
  · exact Array.all_eq_true'.mp originalMarkedPadding48To52 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 48) (stop := 52) (by omega) (by omega))
  by_cases before56 : index < 56
  · exact Array.all_eq_true'.mp originalMarkedPadding52To56 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 52) (stop := 56) (by omega) (by omega))
  exact Array.all_eq_true'.mp originalMarkedPadding56To59 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 56) (stop := 59) (by omega) (by omega))

#print axioms stages
#print axioms seedsChecked
#print axioms rows1Checked


end FiniteTopology.ThirteenElevenActualRoof5MaximalOrdinaryThreePadding00
