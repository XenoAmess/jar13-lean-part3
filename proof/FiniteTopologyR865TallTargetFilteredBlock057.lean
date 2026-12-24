module

public import FiniteTopologyR865CensusExtractMembership
public import FiniteTopologyR865TallTargetFilteredAt07296
public import FiniteTopologyR865TallTargetFilteredAt07312
public import FiniteTopologyR865TallTargetFilteredAt07320
public import FiniteTopologyR865TallTargetFilteredAt07328
public import FiniteTopologyR865TallTargetFilteredAt07344
public import FiniteTopologyR865TallTargetFilteredAt07360
public import FiniteTopologyR865TallTargetFilteredAt07376
public import FiniteTopologyR865TallTargetFilteredAt07392
public import FiniteTopologyR865TallTargetFilteredAt07408


@[expose] public section
namespace FiniteTopology.R865TenTargetGeometry

open MaximalCensusReferee
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem upper_repair_geometry_block_057_covered {seed : Rows} (listed : seed ∈ eligible09Block057.toList) :
    CoversTallSeedExtensions originalTallTenRoster seed := by
  intro target insertion order clean tall enough connected
  obtain ⟨index, bound, aligned⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp listed)
  have limit : index < 128 := bound
  by_cases before0 : index < 16
  · exact repairWindow07296Covered (member_in_census_extract index bound aligned (start := 0) (stop := 16) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before1 : index < 24
  · exact repairWindow07312Covered (member_in_census_extract index bound aligned (start := 16) (stop := 24) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before2 : index < 32
  · exact repairWindow07320Covered (member_in_census_extract index bound aligned (start := 24) (stop := 32) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before3 : index < 48
  · exact repairWindow07328Covered (member_in_census_extract index bound aligned (start := 32) (stop := 48) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before4 : index < 64
  · exact repairWindow07344Covered (member_in_census_extract index bound aligned (start := 48) (stop := 64) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before5 : index < 80
  · exact repairWindow07360Covered (member_in_census_extract index bound aligned (start := 64) (stop := 80) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before6 : index < 96
  · exact repairWindow07376Covered (member_in_census_extract index bound aligned (start := 80) (stop := 96) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before7 : index < 112
  · exact repairWindow07392Covered (member_in_census_extract index bound aligned (start := 96) (stop := 112) (by omega) (by omega)) insertion order clean tall enough connected
  exact repairWindow07408Covered (member_in_census_extract index bound aligned (start := 112) (stop := 128) (by omega) (by omega)) insertion order clean tall enough connected

#print axioms upper_repair_geometry_block_057_covered
end FiniteTopology.R865TenTargetGeometry
