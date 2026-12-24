module

public import FiniteTopologyR865CensusExtractMembership
public import FiniteTopologyR865TallTargetFilteredAt04480
public import FiniteTopologyR865TallTargetFilteredAt04496
public import FiniteTopologyR865TallTargetFilteredAt04512
public import FiniteTopologyR865TallTargetFilteredAt04520
public import FiniteTopologyR865TallTargetFilteredAt04536
public import FiniteTopologyR865TallTargetFilteredAt04544
public import FiniteTopologyR865TallTargetFilteredAt04560
public import FiniteTopologyR865TallTargetFilteredAt04576
public import FiniteTopologyR865TallTargetFilteredAt04592


@[expose] public section
namespace FiniteTopology.R865TenTargetGeometry

open MaximalCensusReferee
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem upper_repair_geometry_block_035_covered {seed : Rows} (listed : seed ∈ eligible09Block035.toList) :
    CoversTallSeedExtensions originalTallTenRoster seed := by
  intro target insertion order clean tall enough connected
  obtain ⟨index, bound, aligned⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp listed)
  have limit : index < 128 := bound
  by_cases before0 : index < 16
  · exact repairWindow04480Covered (member_in_census_extract index bound aligned (start := 0) (stop := 16) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before1 : index < 32
  · exact repairWindow04496Covered (member_in_census_extract index bound aligned (start := 16) (stop := 32) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before2 : index < 40
  · exact repairWindow04512Covered (member_in_census_extract index bound aligned (start := 32) (stop := 40) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before3 : index < 56
  · exact repairWindow04520Covered (member_in_census_extract index bound aligned (start := 40) (stop := 56) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before4 : index < 64
  · exact repairWindow04536Covered (member_in_census_extract index bound aligned (start := 56) (stop := 64) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before5 : index < 80
  · exact repairWindow04544Covered (member_in_census_extract index bound aligned (start := 64) (stop := 80) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before6 : index < 96
  · exact repairWindow04560Covered (member_in_census_extract index bound aligned (start := 80) (stop := 96) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before7 : index < 112
  · exact repairWindow04576Covered (member_in_census_extract index bound aligned (start := 96) (stop := 112) (by omega) (by omega)) insertion order clean tall enough connected
  exact repairWindow04592Covered (member_in_census_extract index bound aligned (start := 112) (stop := 128) (by omega) (by omega)) insertion order clean tall enough connected

#print axioms upper_repair_geometry_block_035_covered
end FiniteTopology.R865TenTargetGeometry
