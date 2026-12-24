module

public import FiniteTopologyR865CensusExtractMembership
public import FiniteTopologyR865TallTargetFilteredAt08704
public import FiniteTopologyR865TallTargetFilteredAt08720
public import FiniteTopologyR865TallTargetFilteredAt08736
public import FiniteTopologyR865TallTargetFilteredAt08752
public import FiniteTopologyR865TallTargetFilteredAt08768


@[expose] public section
namespace FiniteTopology.R865TenTargetGeometry

open MaximalCensusReferee
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem upper_repair_geometry_block_068_covered {seed : Rows} (listed : seed ∈ eligible09Block068.toList) :
    CoversTallSeedExtensions originalTallTenRoster seed := by
  intro target insertion order clean tall enough connected
  obtain ⟨index, bound, aligned⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp listed)
  have limit : index < 68 := bound
  by_cases before0 : index < 16
  · exact repairWindow08704Covered (member_in_census_extract index bound aligned (start := 0) (stop := 16) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before1 : index < 32
  · exact repairWindow08720Covered (member_in_census_extract index bound aligned (start := 16) (stop := 32) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before2 : index < 48
  · exact repairWindow08736Covered (member_in_census_extract index bound aligned (start := 32) (stop := 48) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before3 : index < 64
  · exact repairWindow08752Covered (member_in_census_extract index bound aligned (start := 48) (stop := 64) (by omega) (by omega)) insertion order clean tall enough connected
  exact repairWindow08768Covered (member_in_census_extract index bound aligned (start := 64) (stop := 68) (by omega) (by omega)) insertion order clean tall enough connected

#print axioms upper_repair_geometry_block_068_covered
end FiniteTopology.R865TenTargetGeometry
