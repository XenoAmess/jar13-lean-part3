module

public import FiniteTopologyR865CensusExtractMembership
public import FiniteTopologyR865TallTargetFilteredAt03840
public import FiniteTopologyR865TallTargetFilteredAt03856
public import FiniteTopologyR865TallTargetFilteredAt03872
public import FiniteTopologyR865TallTargetFilteredAt03888
public import FiniteTopologyR865TallTargetFilteredAt03904
public import FiniteTopologyR865TallTargetFilteredAt03920
public import FiniteTopologyR865TallTargetFilteredAt03936
public import FiniteTopologyR865TallTargetFilteredAt03952


@[expose] public section
namespace FiniteTopology.R865TenTargetGeometry

open MaximalCensusReferee
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem upper_repair_geometry_block_030_covered {seed : Rows} (listed : seed ∈ eligible09Block030.toList) :
    CoversTallSeedExtensions originalTallTenRoster seed := by
  intro target insertion order clean tall enough connected
  obtain ⟨index, bound, aligned⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp listed)
  have limit : index < 128 := bound
  by_cases before0 : index < 16
  · exact repairWindow03840Covered (member_in_census_extract index bound aligned (start := 0) (stop := 16) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before1 : index < 32
  · exact repairWindow03856Covered (member_in_census_extract index bound aligned (start := 16) (stop := 32) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before2 : index < 48
  · exact repairWindow03872Covered (member_in_census_extract index bound aligned (start := 32) (stop := 48) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before3 : index < 64
  · exact repairWindow03888Covered (member_in_census_extract index bound aligned (start := 48) (stop := 64) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before4 : index < 80
  · exact repairWindow03904Covered (member_in_census_extract index bound aligned (start := 64) (stop := 80) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before5 : index < 96
  · exact repairWindow03920Covered (member_in_census_extract index bound aligned (start := 80) (stop := 96) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before6 : index < 112
  · exact repairWindow03936Covered (member_in_census_extract index bound aligned (start := 96) (stop := 112) (by omega) (by omega)) insertion order clean tall enough connected
  exact repairWindow03952Covered (member_in_census_extract index bound aligned (start := 112) (stop := 128) (by omega) (by omega)) insertion order clean tall enough connected

#print axioms upper_repair_geometry_block_030_covered
end FiniteTopology.R865TenTargetGeometry
