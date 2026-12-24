module

public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Seed0
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Seed1
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Seed2
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Seed3
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window000To008
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window008To016
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window016To024
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window024To032
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window032To040
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window040To048
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window048To056
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window056To064
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window064To072
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window072To080
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window080To088
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window088To096
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window096To104
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window104To112
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window112To120
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window120To128
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window128To136
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window136To144
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window144To152
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window152To160
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window160To168
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window168To176
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window176To184
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window184To192
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window192To200
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window200To208
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window208To216
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window216To224
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window224To232
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window232To240
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window240To248
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window248To256
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window256To264
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window264To272
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window272To280
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window280To288
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window288To296
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window296To304
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window304To312
public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Window312To317
public import FiniteTopologyR865CensusExtractMembership

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding16

open Topology ThirteenExceptionalTenCoreMarkCheck
set_option maxRecDepth 120000
set_option maxHeartbeats 0


private theorem validPaddingRow {row : Rows} (member : row ∈ rows1) :
    orderCheck 12 row = true ∧ markedCutCheck 12 markedRows row = true := by
  obtain ⟨index, bound, aligned⟩ := Array.mem_iff_getElem.mp member
  have stop : index < 317 := by simpa only [countPaddingRows] using bound
  by_cases before8 : index < 8
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows000To008 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 0) (stop := 8) (by omega) (by omega)))
  by_cases before16 : index < 16
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows008To016 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 8) (stop := 16) (by omega) (by omega)))
  by_cases before24 : index < 24
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows016To024 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 16) (stop := 24) (by omega) (by omega)))
  by_cases before32 : index < 32
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows024To032 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 24) (stop := 32) (by omega) (by omega)))
  by_cases before40 : index < 40
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows032To040 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 32) (stop := 40) (by omega) (by omega)))
  by_cases before48 : index < 48
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows040To048 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 40) (stop := 48) (by omega) (by omega)))
  by_cases before56 : index < 56
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows048To056 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 48) (stop := 56) (by omega) (by omega)))
  by_cases before64 : index < 64
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows056To064 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 56) (stop := 64) (by omega) (by omega)))
  by_cases before72 : index < 72
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows064To072 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 64) (stop := 72) (by omega) (by omega)))
  by_cases before80 : index < 80
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows072To080 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 72) (stop := 80) (by omega) (by omega)))
  by_cases before88 : index < 88
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows080To088 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 80) (stop := 88) (by omega) (by omega)))
  by_cases before96 : index < 96
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows088To096 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 88) (stop := 96) (by omega) (by omega)))
  by_cases before104 : index < 104
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows096To104 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 96) (stop := 104) (by omega) (by omega)))
  by_cases before112 : index < 112
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows104To112 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 104) (stop := 112) (by omega) (by omega)))
  by_cases before120 : index < 120
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows112To120 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 112) (stop := 120) (by omega) (by omega)))
  by_cases before128 : index < 128
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows120To128 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 120) (stop := 128) (by omega) (by omega)))
  by_cases before136 : index < 136
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows128To136 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 128) (stop := 136) (by omega) (by omega)))
  by_cases before144 : index < 144
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows136To144 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 136) (stop := 144) (by omega) (by omega)))
  by_cases before152 : index < 152
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows144To152 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 144) (stop := 152) (by omega) (by omega)))
  by_cases before160 : index < 160
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows152To160 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 152) (stop := 160) (by omega) (by omega)))
  by_cases before168 : index < 168
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows160To168 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 160) (stop := 168) (by omega) (by omega)))
  by_cases before176 : index < 176
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows168To176 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 168) (stop := 176) (by omega) (by omega)))
  by_cases before184 : index < 184
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows176To184 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 176) (stop := 184) (by omega) (by omega)))
  by_cases before192 : index < 192
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows184To192 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 184) (stop := 192) (by omega) (by omega)))
  by_cases before200 : index < 200
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows192To200 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 192) (stop := 200) (by omega) (by omega)))
  by_cases before208 : index < 208
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows200To208 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 200) (stop := 208) (by omega) (by omega)))
  by_cases before216 : index < 216
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows208To216 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 208) (stop := 216) (by omega) (by omega)))
  by_cases before224 : index < 224
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows216To224 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 216) (stop := 224) (by omega) (by omega)))
  by_cases before232 : index < 232
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows224To232 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 224) (stop := 232) (by omega) (by omega)))
  by_cases before240 : index < 240
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows232To240 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 232) (stop := 240) (by omega) (by omega)))
  by_cases before248 : index < 248
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows240To248 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 240) (stop := 248) (by omega) (by omega)))
  by_cases before256 : index < 256
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows248To256 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 248) (stop := 256) (by omega) (by omega)))
  by_cases before264 : index < 264
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows256To264 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 256) (stop := 264) (by omega) (by omega)))
  by_cases before272 : index < 272
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows264To272 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 264) (stop := 272) (by omega) (by omega)))
  by_cases before280 : index < 280
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows272To280 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 272) (stop := 280) (by omega) (by omega)))
  by_cases before288 : index < 288
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows280To288 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 280) (stop := 288) (by omega) (by omega)))
  by_cases before296 : index < 296
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows288To296 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 288) (stop := 296) (by omega) (by omega)))
  by_cases before304 : index < 304
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows296To304 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 296) (stop := 304) (by omega) (by omega)))
  by_cases before312 : index < 312
  · exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows304To312 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 304) (stop := 312) (by omega) (by omega)))
  exact Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp originalPaddingRows312To317 row
      (MaximalCensusReferee.member_in_census_extract index bound aligned
        (start := 312) (stop := 317) (by omega) (by omega)))

private theorem checked : checkBeatRowStage 11 seeds rows1 certificates = true := by
  refine Bool.and_eq_true_iff.mpr ⟨Array.all_eq_true'.mpr (fun row listed => (validPaddingRow listed).1), ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by simp only [countSeeds, countPaddingCertificates, beq_self_eq_true], ?_⟩
  refine Array.all_eq_true'.mpr ?_
  intro index registered
  have within : index < seeds.size := Array.mem_range.mp registered
  have certified : index < certificates.size := by simpa only [countSeeds, countPaddingCertificates] using within
  rw [Array.getElem?_eq_getElem within, Array.getElem?_eq_getElem certified]
  have cases : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by rw [countSeeds] at within; omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact originalPaddingSeed0
  · exact originalPaddingSeed1
  · exact originalPaddingSeed2
  · exact originalPaddingSeed3

theorem stages : CheckedBeatRowStages 11 seeds 1 rows1 :=
  .append .done certificates checked

theorem seedsChecked : seeds.all (markedCutCheck 11 markedRows) = true := by
  rw [← Array.all_toList]
  decide +kernel

theorem rows1Checked : rows1.all (markedCutCheck 12 markedRows) = true :=
  Array.all_eq_true'.mpr (fun row listed => (validPaddingRow listed).2)

#print axioms stages
#print axioms seedsChecked
#print axioms rows1Checked

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding16
