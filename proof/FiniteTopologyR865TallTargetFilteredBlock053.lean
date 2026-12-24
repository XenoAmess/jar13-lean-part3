module

public import FiniteTopologyR865CensusExtractMembership
public import FiniteTopologyR865TallTargetFilteredAt06784
public import FiniteTopologyR865TallTargetFilteredAt06800
public import FiniteTopologyR865TallTargetFilteredAt06816
public import FiniteTopologyR865TallTargetFilteredAt06832
public import FiniteTopologyR865TallTargetFilteredAt06848
public import FiniteTopologyR865TallTargetFilteredAt06864
public import FiniteTopologyR865TallTargetFilteredAt06880
public import FiniteTopologyR865TallTargetFilteredAt06896


@[expose] public section
namespace FiniteTopology.R865TenTargetGeometry

open MaximalCensusReferee
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem upper_repair_geometry_block_053_covered {seed : Rows} (listed : seed ∈ eligible09Block053.toList) :
    CoversTallSeedExtensions originalTallTenRoster seed := by
  intro target insertion order clean tall enough connected
  obtain ⟨index, bound, aligned⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp listed)
  have limit : index < 128 := bound
  by_cases before0 : index < 16
  · exact repairWindow06784Covered (member_in_census_extract index bound aligned (start := 0) (stop := 16) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before1 : index < 32
  · exact repairWindow06800Covered (member_in_census_extract index bound aligned (start := 16) (stop := 32) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before2 : index < 48
  · exact repairWindow06816Covered (member_in_census_extract index bound aligned (start := 32) (stop := 48) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before3 : index < 64
  · exact repairWindow06832Covered (member_in_census_extract index bound aligned (start := 48) (stop := 64) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before4 : index < 80
  · exact repairWindow06848Covered (member_in_census_extract index bound aligned (start := 64) (stop := 80) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before5 : index < 96
  · exact repairWindow06864Covered (member_in_census_extract index bound aligned (start := 80) (stop := 96) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before6 : index < 112
  · exact repairWindow06880Covered (member_in_census_extract index bound aligned (start := 96) (stop := 112) (by omega) (by omega)) insertion order clean tall enough connected
  exact repairWindow06896Covered (member_in_census_extract index bound aligned (start := 112) (stop := 128) (by omega) (by omega)) insertion order clean tall enough connected

#print axioms upper_repair_geometry_block_053_covered
end FiniteTopology.R865TenTargetGeometry
