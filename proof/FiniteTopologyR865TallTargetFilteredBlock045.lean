module

public import FiniteTopologyR865CensusExtractMembership
public import FiniteTopologyR865TallTargetFilteredAt05760
public import FiniteTopologyR865TallTargetFilteredAt05776
public import FiniteTopologyR865TallTargetFilteredAt05792
public import FiniteTopologyR865TallTargetFilteredAt05808
public import FiniteTopologyR865TallTargetFilteredAt05816
public import FiniteTopologyR865TallTargetFilteredAt05824
public import FiniteTopologyR865TallTargetFilteredAt05832
public import FiniteTopologyR865TallTargetFilteredAt05848
public import FiniteTopologyR865TallTargetFilteredAt05864
public import FiniteTopologyR865TallTargetFilteredAt05872


@[expose] public section
namespace FiniteTopology.R865TenTargetGeometry

open MaximalCensusReferee
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem upper_repair_geometry_block_045_covered {seed : Rows} (listed : seed ∈ eligible09Block045.toList) :
    CoversTallSeedExtensions originalTallTenRoster seed := by
  intro target insertion order clean tall enough connected
  obtain ⟨index, bound, aligned⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp listed)
  have limit : index < 128 := bound
  by_cases before0 : index < 16
  · exact repairWindow05760Covered (member_in_census_extract index bound aligned (start := 0) (stop := 16) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before1 : index < 32
  · exact repairWindow05776Covered (member_in_census_extract index bound aligned (start := 16) (stop := 32) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before2 : index < 48
  · exact repairWindow05792Covered (member_in_census_extract index bound aligned (start := 32) (stop := 48) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before3 : index < 56
  · exact repairWindow05808Covered (member_in_census_extract index bound aligned (start := 48) (stop := 56) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before4 : index < 64
  · exact repairWindow05816Covered (member_in_census_extract index bound aligned (start := 56) (stop := 64) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before5 : index < 72
  · exact repairWindow05824Covered (member_in_census_extract index bound aligned (start := 64) (stop := 72) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before6 : index < 88
  · exact repairWindow05832Covered (member_in_census_extract index bound aligned (start := 72) (stop := 88) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before7 : index < 104
  · exact repairWindow05848Covered (member_in_census_extract index bound aligned (start := 88) (stop := 104) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before8 : index < 112
  · exact repairWindow05864Covered (member_in_census_extract index bound aligned (start := 104) (stop := 112) (by omega) (by omega)) insertion order clean tall enough connected
  exact repairWindow05872Covered (member_in_census_extract index bound aligned (start := 112) (stop := 128) (by omega) (by omega)) insertion order clean tall enough connected

#print axioms upper_repair_geometry_block_045_covered
end FiniteTopology.R865TenTargetGeometry
