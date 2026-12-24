module

public import FiniteTopologyR865CensusExtractMembership
public import FiniteTopologyR865TenTypedDispositionBlock38At000
public import FiniteTopologyR865TenTypedDispositionBlock38At032
public import FiniteTopologyR865TenTypedDispositionBlock38At064

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_block_38 {row : Rows} (listed : row ∈ originalTallTenRosterBlock38.toList) :
    VerifiedTenSurvivorDisposition row := by
  obtain ⟨index,bound,aligned⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp listed)
  have limit : index < 69 := bound
  by_cases before0 : index < 8
  · exact typed_original_dispositions_38_000 (member_in_census_extract index bound aligned (start := 0) (stop := 8) (by omega) (by omega))
  by_cases before1 : index < 16
  · exact typed_original_dispositions_38_008 (member_in_census_extract index bound aligned (start := 8) (stop := 16) (by omega) (by omega))
  by_cases before2 : index < 24
  · exact typed_original_dispositions_38_016 (member_in_census_extract index bound aligned (start := 16) (stop := 24) (by omega) (by omega))
  by_cases before3 : index < 32
  · exact typed_original_dispositions_38_024 (member_in_census_extract index bound aligned (start := 24) (stop := 32) (by omega) (by omega))
  by_cases before4 : index < 40
  · exact typed_original_dispositions_38_032 (member_in_census_extract index bound aligned (start := 32) (stop := 40) (by omega) (by omega))
  by_cases before5 : index < 48
  · exact typed_original_dispositions_38_040 (member_in_census_extract index bound aligned (start := 40) (stop := 48) (by omega) (by omega))
  by_cases before6 : index < 56
  · exact typed_original_dispositions_38_048 (member_in_census_extract index bound aligned (start := 48) (stop := 56) (by omega) (by omega))
  by_cases before7 : index < 64
  · exact typed_original_dispositions_38_056 (member_in_census_extract index bound aligned (start := 56) (stop := 64) (by omega) (by omega))
  exact typed_original_dispositions_38_064 (member_in_census_extract index bound aligned (start := 64) (stop := 69) (by omega) (by omega))

#print axioms typed_original_dispositions_block_38
end FiniteTopology.R865TenTargetReplay
