module

public import FiniteTopologyR865CensusExtractMembership
public import FiniteTopologyR865TallTargetFilteredAt05632
public import FiniteTopologyR865TallTargetFilteredAt05648
public import FiniteTopologyR865TallTargetFilteredAt05656
public import FiniteTopologyR865TallTargetFilteredAt05664
public import FiniteTopologyR865TallTargetFilteredAt05680
public import FiniteTopologyR865TallTargetFilteredAt05696
public import FiniteTopologyR865TallTargetFilteredAt05712
public import FiniteTopologyR865TallTargetFilteredAt05728
public import FiniteTopologyR865TallTargetFilteredAt05736
public import FiniteTopologyR865TallTargetFilteredAt05744
public import FiniteTopologyR865TallTargetFilteredAt05752


@[expose] public section
namespace FiniteTopology.R865TenTargetGeometry

open MaximalCensusReferee
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem upper_repair_geometry_block_044_covered {seed : Rows} (listed : seed ∈ eligible09Block044.toList) :
    CoversTallSeedExtensions originalTallTenRoster seed := by
  intro target insertion order clean tall enough connected
  obtain ⟨index, bound, aligned⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp listed)
  have limit : index < 128 := bound
  by_cases before0 : index < 16
  · exact repairWindow05632Covered (member_in_census_extract index bound aligned (start := 0) (stop := 16) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before1 : index < 24
  · exact repairWindow05648Covered (member_in_census_extract index bound aligned (start := 16) (stop := 24) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before2 : index < 32
  · exact repairWindow05656Covered (member_in_census_extract index bound aligned (start := 24) (stop := 32) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before3 : index < 48
  · exact repairWindow05664Covered (member_in_census_extract index bound aligned (start := 32) (stop := 48) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before4 : index < 64
  · exact repairWindow05680Covered (member_in_census_extract index bound aligned (start := 48) (stop := 64) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before5 : index < 80
  · exact repairWindow05696Covered (member_in_census_extract index bound aligned (start := 64) (stop := 80) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before6 : index < 96
  · exact repairWindow05712Covered (member_in_census_extract index bound aligned (start := 80) (stop := 96) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before7 : index < 104
  · exact repairWindow05728Covered (member_in_census_extract index bound aligned (start := 96) (stop := 104) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before8 : index < 112
  · exact repairWindow05736Covered (member_in_census_extract index bound aligned (start := 104) (stop := 112) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before9 : index < 120
  · exact repairWindow05744Covered (member_in_census_extract index bound aligned (start := 112) (stop := 120) (by omega) (by omega)) insertion order clean tall enough connected
  exact repairWindow05752Covered (member_in_census_extract index bound aligned (start := 120) (stop := 128) (by omega) (by omega)) insertion order clean tall enough connected

#print axioms upper_repair_geometry_block_044_covered
end FiniteTopology.R865TenTargetGeometry
