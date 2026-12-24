module

public import FiniteTopologyR865CensusExtractMembership
public import FiniteTopologyR865TenTypedMixedDispositionRosterPilot017
public import FiniteTopologyR865TenTypedDispositionBlock17At000
public import FiniteTopologyR865TenTypedDispositionBlock17At032
public import FiniteTopologyR865TenTypedDispositionBlock17At064
public import FiniteTopologyR865TenTypedDispositionBlock17At096

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_block_17 {row : Rows} (listed : row ∈ originalTallTenRosterBlock17.toList) :
    VerifiedTenSurvivorDisposition row := by
  obtain ⟨index,bound,aligned⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp listed)
  have limit : index < 128 := bound
  by_cases before0 : index < 8
  · exact all_dispositions_of_original_roster_017_at_0 (member_in_census_extract index bound aligned (start := 0) (stop := 8) (by omega) (by omega))
  by_cases before1 : index < 16
  · exact typed_original_dispositions_17_008 (member_in_census_extract index bound aligned (start := 8) (stop := 16) (by omega) (by omega))
  by_cases before2 : index < 24
  · exact typed_original_dispositions_17_016 (member_in_census_extract index bound aligned (start := 16) (stop := 24) (by omega) (by omega))
  by_cases before3 : index < 32
  · exact typed_original_dispositions_17_024 (member_in_census_extract index bound aligned (start := 24) (stop := 32) (by omega) (by omega))
  by_cases before4 : index < 40
  · exact typed_original_dispositions_17_032 (member_in_census_extract index bound aligned (start := 32) (stop := 40) (by omega) (by omega))
  by_cases before5 : index < 48
  · exact typed_original_dispositions_17_040 (member_in_census_extract index bound aligned (start := 40) (stop := 48) (by omega) (by omega))
  by_cases before6 : index < 56
  · exact typed_original_dispositions_17_048 (member_in_census_extract index bound aligned (start := 48) (stop := 56) (by omega) (by omega))
  by_cases before7 : index < 64
  · exact typed_original_dispositions_17_056 (member_in_census_extract index bound aligned (start := 56) (stop := 64) (by omega) (by omega))
  by_cases before8 : index < 72
  · exact typed_original_dispositions_17_064 (member_in_census_extract index bound aligned (start := 64) (stop := 72) (by omega) (by omega))
  by_cases before9 : index < 80
  · exact typed_original_dispositions_17_072 (member_in_census_extract index bound aligned (start := 72) (stop := 80) (by omega) (by omega))
  by_cases before10 : index < 88
  · exact typed_original_dispositions_17_080 (member_in_census_extract index bound aligned (start := 80) (stop := 88) (by omega) (by omega))
  by_cases before11 : index < 96
  · exact typed_original_dispositions_17_088 (member_in_census_extract index bound aligned (start := 88) (stop := 96) (by omega) (by omega))
  by_cases before12 : index < 104
  · exact typed_original_dispositions_17_096 (member_in_census_extract index bound aligned (start := 96) (stop := 104) (by omega) (by omega))
  by_cases before13 : index < 112
  · exact typed_original_dispositions_17_104 (member_in_census_extract index bound aligned (start := 104) (stop := 112) (by omega) (by omega))
  by_cases before14 : index < 120
  · exact typed_original_dispositions_17_112 (member_in_census_extract index bound aligned (start := 112) (stop := 120) (by omega) (by omega))
  exact typed_original_dispositions_17_120 (member_in_census_extract index bound aligned (start := 120) (stop := 128) (by omega) (by omega))

#print axioms typed_original_dispositions_block_17
end FiniteTopology.R865TenTargetReplay
