module

public import FiniteTopologyR865CensusExtractMembership
public import FiniteTopologyR865TallTargetFilteredAt04864
public import FiniteTopologyR865TallTargetFilteredAt04872
public import FiniteTopologyR865TallTargetFilteredAt04880
public import FiniteTopologyR865TallTargetFilteredAt04896
public import FiniteTopologyR865TallTargetFilteredAt04912
public import FiniteTopologyR865TallTargetFilteredAt04928
public import FiniteTopologyR865TallTargetFilteredAt04944
public import FiniteTopologyR865TallTargetFilteredAt04960
public import FiniteTopologyR865TallTargetFilteredAt04976


@[expose] public section
namespace FiniteTopology.R865TenTargetGeometry

open MaximalCensusReferee
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem upper_repair_geometry_block_038_covered {seed : Rows} (listed : seed ∈ eligible09Block038.toList) :
    CoversTallSeedExtensions originalTallTenRoster seed := by
  intro target insertion order clean tall enough connected
  obtain ⟨index, bound, aligned⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp listed)
  have limit : index < 128 := bound
  by_cases before0 : index < 8
  · exact repairWindow04864Covered (member_in_census_extract index bound aligned (start := 0) (stop := 8) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before1 : index < 16
  · exact repairWindow04872Covered (member_in_census_extract index bound aligned (start := 8) (stop := 16) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before2 : index < 32
  · exact repairWindow04880Covered (member_in_census_extract index bound aligned (start := 16) (stop := 32) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before3 : index < 48
  · exact repairWindow04896Covered (member_in_census_extract index bound aligned (start := 32) (stop := 48) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before4 : index < 64
  · exact repairWindow04912Covered (member_in_census_extract index bound aligned (start := 48) (stop := 64) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before5 : index < 80
  · exact repairWindow04928Covered (member_in_census_extract index bound aligned (start := 64) (stop := 80) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before6 : index < 96
  · exact repairWindow04944Covered (member_in_census_extract index bound aligned (start := 80) (stop := 96) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before7 : index < 112
  · exact repairWindow04960Covered (member_in_census_extract index bound aligned (start := 96) (stop := 112) (by omega) (by omega)) insertion order clean tall enough connected
  exact repairWindow04976Covered (member_in_census_extract index bound aligned (start := 112) (stop := 128) (by omega) (by omega)) insertion order clean tall enough connected

#print axioms upper_repair_geometry_block_038_covered
end FiniteTopology.R865TenTargetGeometry
