module

public import FiniteTopologyR865CensusExtractMembership
public import FiniteTopologyR865TallTargetUpperRepairPilot03456
public import FiniteTopologyR865TallTargetFilteredAt03464
public import FiniteTopologyR865TallTargetFilteredAt03480
public import FiniteTopologyR865TallTargetFilteredAt03496
public import FiniteTopologyR865TallTargetFilteredAt03512
public import FiniteTopologyR865TallTargetFilteredAt03528
public import FiniteTopologyR865TallTargetFilteredAt03544
public import FiniteTopologyR865TallTargetFilteredAt03560
public import FiniteTopologyR865TallTargetFilteredAt03576


@[expose] public section
namespace FiniteTopology.R865TenTargetGeometry

open MaximalCensusReferee
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem upper_repair_geometry_block_027_covered {seed : Rows} (listed : seed ∈ eligible09Block027.toList) :
    CoversTallSeedExtensions originalTallTenRoster seed := by
  intro target insertion order clean tall enough connected
  obtain ⟨index, bound, aligned⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp listed)
  have limit : index < 128 := bound
  by_cases before0 : index < 8
  · exact upper_repair_pilot_03456_covered (member_in_census_extract index bound aligned (start := 0) (stop := 8) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before1 : index < 24
  · exact repairWindow03464Covered (member_in_census_extract index bound aligned (start := 8) (stop := 24) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before2 : index < 40
  · exact repairWindow03480Covered (member_in_census_extract index bound aligned (start := 24) (stop := 40) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before3 : index < 56
  · exact repairWindow03496Covered (member_in_census_extract index bound aligned (start := 40) (stop := 56) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before4 : index < 72
  · exact repairWindow03512Covered (member_in_census_extract index bound aligned (start := 56) (stop := 72) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before5 : index < 88
  · exact repairWindow03528Covered (member_in_census_extract index bound aligned (start := 72) (stop := 88) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before6 : index < 104
  · exact repairWindow03544Covered (member_in_census_extract index bound aligned (start := 88) (stop := 104) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before7 : index < 120
  · exact repairWindow03560Covered (member_in_census_extract index bound aligned (start := 104) (stop := 120) (by omega) (by omega)) insertion order clean tall enough connected
  exact repairWindow03576Covered (member_in_census_extract index bound aligned (start := 120) (stop := 128) (by omega) (by omega)) insertion order clean tall enough connected

#print axioms upper_repair_geometry_block_027_covered
end FiniteTopology.R865TenTargetGeometry
