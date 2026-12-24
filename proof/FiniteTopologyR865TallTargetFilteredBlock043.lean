module

public import FiniteTopologyR865CensusExtractMembership
public import FiniteTopologyR865TallTargetFilteredAt05504
public import FiniteTopologyR865TallTargetFilteredAt05512
public import FiniteTopologyR865TallTargetFilteredAt05520
public import FiniteTopologyR865TallTargetFilteredAt05528
public import FiniteTopologyR865TallTargetFilteredAt05536
public import FiniteTopologyR865TallTargetFilteredAt05552
public import FiniteTopologyR865TallTargetFilteredAt05568
public import FiniteTopologyR865TallTargetFilteredAt05584
public import FiniteTopologyR865TallTargetFilteredAt05600
public import FiniteTopologyR865TallTargetFilteredAt05616
public import FiniteTopologyR865TallTargetFilteredAt05624


@[expose] public section
namespace FiniteTopology.R865TenTargetGeometry

open MaximalCensusReferee
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem upper_repair_geometry_block_043_covered {seed : Rows} (listed : seed ∈ eligible09Block043.toList) :
    CoversTallSeedExtensions originalTallTenRoster seed := by
  intro target insertion order clean tall enough connected
  obtain ⟨index, bound, aligned⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp listed)
  have limit : index < 128 := bound
  by_cases before0 : index < 8
  · exact repairWindow05504Covered (member_in_census_extract index bound aligned (start := 0) (stop := 8) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before1 : index < 16
  · exact repairWindow05512Covered (member_in_census_extract index bound aligned (start := 8) (stop := 16) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before2 : index < 24
  · exact repairWindow05520Covered (member_in_census_extract index bound aligned (start := 16) (stop := 24) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before3 : index < 32
  · exact repairWindow05528Covered (member_in_census_extract index bound aligned (start := 24) (stop := 32) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before4 : index < 48
  · exact repairWindow05536Covered (member_in_census_extract index bound aligned (start := 32) (stop := 48) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before5 : index < 64
  · exact repairWindow05552Covered (member_in_census_extract index bound aligned (start := 48) (stop := 64) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before6 : index < 80
  · exact repairWindow05568Covered (member_in_census_extract index bound aligned (start := 64) (stop := 80) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before7 : index < 96
  · exact repairWindow05584Covered (member_in_census_extract index bound aligned (start := 80) (stop := 96) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before8 : index < 112
  · exact repairWindow05600Covered (member_in_census_extract index bound aligned (start := 96) (stop := 112) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before9 : index < 120
  · exact repairWindow05616Covered (member_in_census_extract index bound aligned (start := 112) (stop := 120) (by omega) (by omega)) insertion order clean tall enough connected
  exact repairWindow05624Covered (member_in_census_extract index bound aligned (start := 120) (stop := 128) (by omega) (by omega)) insertion order clean tall enough connected

#print axioms upper_repair_geometry_block_043_covered
end FiniteTopology.R865TenTargetGeometry
