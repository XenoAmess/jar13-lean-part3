module

public import FiniteTopologyR865CensusExtractMembership
public import FiniteTopologyR865TallTargetFilteredAt07424
public import FiniteTopologyR865TallTargetFilteredAt07440
public import FiniteTopologyR865TallTargetFilteredAt07456
public import FiniteTopologyR865TallTargetFilteredAt07472
public import FiniteTopologyR865TallTargetFilteredAt07480
public import FiniteTopologyR865TallTargetFilteredAt07488
public import FiniteTopologyR865TallTargetFilteredAt07504
public import FiniteTopologyR865TallTargetFilteredAt07520
public import FiniteTopologyR865TallTargetFilteredAt07528
public import FiniteTopologyR865TallTargetFilteredAt07544


@[expose] public section
namespace FiniteTopology.R865TenTargetGeometry

open MaximalCensusReferee
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem upper_repair_geometry_block_058_covered {seed : Rows} (listed : seed ∈ eligible09Block058.toList) :
    CoversTallSeedExtensions originalTallTenRoster seed := by
  intro target insertion order clean tall enough connected
  obtain ⟨index, bound, aligned⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp listed)
  have limit : index < 128 := bound
  by_cases before0 : index < 16
  · exact repairWindow07424Covered (member_in_census_extract index bound aligned (start := 0) (stop := 16) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before1 : index < 32
  · exact repairWindow07440Covered (member_in_census_extract index bound aligned (start := 16) (stop := 32) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before2 : index < 48
  · exact repairWindow07456Covered (member_in_census_extract index bound aligned (start := 32) (stop := 48) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before3 : index < 56
  · exact repairWindow07472Covered (member_in_census_extract index bound aligned (start := 48) (stop := 56) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before4 : index < 64
  · exact repairWindow07480Covered (member_in_census_extract index bound aligned (start := 56) (stop := 64) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before5 : index < 80
  · exact repairWindow07488Covered (member_in_census_extract index bound aligned (start := 64) (stop := 80) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before6 : index < 96
  · exact repairWindow07504Covered (member_in_census_extract index bound aligned (start := 80) (stop := 96) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before7 : index < 104
  · exact repairWindow07520Covered (member_in_census_extract index bound aligned (start := 96) (stop := 104) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before8 : index < 120
  · exact repairWindow07528Covered (member_in_census_extract index bound aligned (start := 104) (stop := 120) (by omega) (by omega)) insertion order clean tall enough connected
  exact repairWindow07544Covered (member_in_census_extract index bound aligned (start := 120) (stop := 128) (by omega) (by omega)) insertion order clean tall enough connected

#print axioms upper_repair_geometry_block_058_covered
end FiniteTopology.R865TenTargetGeometry
