module

public import FiniteTopologyR865CensusExtractMembership
public import FiniteTopologyR865TallTargetFilteredAt07040
public import FiniteTopologyR865TallTargetFilteredAt07056
public import FiniteTopologyR865TallTargetFilteredAt07072
public import FiniteTopologyR865TallTargetFilteredAt07088
public import FiniteTopologyR865TallTargetFilteredAt07096
public import FiniteTopologyR865TallTargetFilteredAt07112
public import FiniteTopologyR865TallTargetFilteredAt07128
public import FiniteTopologyR865TallTargetFilteredAt07144
public import FiniteTopologyR865TallTargetFilteredAt07160


@[expose] public section
namespace FiniteTopology.R865TenTargetGeometry

open MaximalCensusReferee
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem upper_repair_geometry_block_055_covered {seed : Rows} (listed : seed ∈ eligible09Block055.toList) :
    CoversTallSeedExtensions originalTallTenRoster seed := by
  intro target insertion order clean tall enough connected
  obtain ⟨index, bound, aligned⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp listed)
  have limit : index < 128 := bound
  by_cases before0 : index < 16
  · exact repairWindow07040Covered (member_in_census_extract index bound aligned (start := 0) (stop := 16) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before1 : index < 32
  · exact repairWindow07056Covered (member_in_census_extract index bound aligned (start := 16) (stop := 32) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before2 : index < 48
  · exact repairWindow07072Covered (member_in_census_extract index bound aligned (start := 32) (stop := 48) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before3 : index < 56
  · exact repairWindow07088Covered (member_in_census_extract index bound aligned (start := 48) (stop := 56) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before4 : index < 72
  · exact repairWindow07096Covered (member_in_census_extract index bound aligned (start := 56) (stop := 72) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before5 : index < 88
  · exact repairWindow07112Covered (member_in_census_extract index bound aligned (start := 72) (stop := 88) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before6 : index < 104
  · exact repairWindow07128Covered (member_in_census_extract index bound aligned (start := 88) (stop := 104) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before7 : index < 120
  · exact repairWindow07144Covered (member_in_census_extract index bound aligned (start := 104) (stop := 120) (by omega) (by omega)) insertion order clean tall enough connected
  exact repairWindow07160Covered (member_in_census_extract index bound aligned (start := 120) (stop := 128) (by omega) (by omega)) insertion order clean tall enough connected

#print axioms upper_repair_geometry_block_055_covered
end FiniteTopology.R865TenTargetGeometry
