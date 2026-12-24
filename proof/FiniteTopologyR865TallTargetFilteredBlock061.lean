module

public import FiniteTopologyR865CensusExtractMembership
public import FiniteTopologyR865TallTargetFilteredAt07808
public import FiniteTopologyR865TallTargetFilteredAt07816
public import FiniteTopologyR865TallTargetFilteredAt07832
public import FiniteTopologyR865TallTargetFilteredAt07848
public import FiniteTopologyR865TallTargetFilteredAt07864
public import FiniteTopologyR865TallTargetFilteredAt07880
public import FiniteTopologyR865TallTargetFilteredAt07896
public import FiniteTopologyR865TallTargetFilteredAt07912
public import FiniteTopologyR865TallTargetFilteredAt07920


@[expose] public section
namespace FiniteTopology.R865TenTargetGeometry

open MaximalCensusReferee
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem upper_repair_geometry_block_061_covered {seed : Rows} (listed : seed ∈ eligible09Block061.toList) :
    CoversTallSeedExtensions originalTallTenRoster seed := by
  intro target insertion order clean tall enough connected
  obtain ⟨index, bound, aligned⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp listed)
  have limit : index < 128 := bound
  by_cases before0 : index < 8
  · exact repairWindow07808Covered (member_in_census_extract index bound aligned (start := 0) (stop := 8) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before1 : index < 24
  · exact repairWindow07816Covered (member_in_census_extract index bound aligned (start := 8) (stop := 24) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before2 : index < 40
  · exact repairWindow07832Covered (member_in_census_extract index bound aligned (start := 24) (stop := 40) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before3 : index < 56
  · exact repairWindow07848Covered (member_in_census_extract index bound aligned (start := 40) (stop := 56) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before4 : index < 72
  · exact repairWindow07864Covered (member_in_census_extract index bound aligned (start := 56) (stop := 72) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before5 : index < 88
  · exact repairWindow07880Covered (member_in_census_extract index bound aligned (start := 72) (stop := 88) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before6 : index < 104
  · exact repairWindow07896Covered (member_in_census_extract index bound aligned (start := 88) (stop := 104) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before7 : index < 112
  · exact repairWindow07912Covered (member_in_census_extract index bound aligned (start := 104) (stop := 112) (by omega) (by omega)) insertion order clean tall enough connected
  exact repairWindow07920Covered (member_in_census_extract index bound aligned (start := 112) (stop := 128) (by omega) (by omega)) insertion order clean tall enough connected

#print axioms upper_repair_geometry_block_061_covered
end FiniteTopology.R865TenTargetGeometry
