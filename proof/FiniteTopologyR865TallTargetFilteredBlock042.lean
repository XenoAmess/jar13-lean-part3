module

public import FiniteTopologyR865CensusExtractMembership
public import FiniteTopologyR865TallTargetFilteredAt05376
public import FiniteTopologyR865TallTargetFilteredAt05392
public import FiniteTopologyR865TallTargetFilteredAt05408
public import FiniteTopologyR865TallTargetFilteredAt05424
public import FiniteTopologyR865TallTargetFilteredAt05440
public import FiniteTopologyR865TallTargetSparseLocalPart173At05448
public import FiniteTopologyR865TallTargetFilteredAt05456
public import FiniteTopologyR865TallTargetFilteredAt05472
public import FiniteTopologyR865TallTargetFilteredAt05480
public import FiniteTopologyR865TallTargetFilteredAt05488
public import FiniteTopologyR865TallTargetFilteredAt05496


@[expose] public section
namespace FiniteTopology.R865TenTargetGeometry

open MaximalCensusReferee
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem upper_repair_geometry_block_042_covered {seed : Rows} (listed : seed ∈ eligible09Block042.toList) :
    CoversTallSeedExtensions originalTallTenRoster seed := by
  intro target insertion order clean tall enough connected
  obtain ⟨index, bound, aligned⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp listed)
  have limit : index < 128 := bound
  by_cases before0 : index < 16
  · exact repairWindow05376Covered (member_in_census_extract index bound aligned (start := 0) (stop := 16) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before1 : index < 32
  · exact repairWindow05392Covered (member_in_census_extract index bound aligned (start := 16) (stop := 32) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before2 : index < 48
  · exact repairWindow05408Covered (member_in_census_extract index bound aligned (start := 32) (stop := 48) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before3 : index < 64
  · exact repairWindow05424Covered (member_in_census_extract index bound aligned (start := 48) (stop := 64) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before4 : index < 72
  · exact repairWindow05440Covered (member_in_census_extract index bound aligned (start := 64) (stop := 72) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before5 : index < 80
  · exact (TallSeedDisposition.covers_extensions (show TallSeedDisposition originalTallTenRoster seed from Or.inr (originalTallSparse173At05448Covered (member_in_census_extract index bound aligned (start := 72) (stop := 80) (by omega) (by omega))))) insertion order clean tall enough connected
  by_cases before6 : index < 96
  · exact repairWindow05456Covered (member_in_census_extract index bound aligned (start := 80) (stop := 96) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before7 : index < 104
  · exact repairWindow05472Covered (member_in_census_extract index bound aligned (start := 96) (stop := 104) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before8 : index < 112
  · exact repairWindow05480Covered (member_in_census_extract index bound aligned (start := 104) (stop := 112) (by omega) (by omega)) insertion order clean tall enough connected
  by_cases before9 : index < 120
  · exact repairWindow05488Covered (member_in_census_extract index bound aligned (start := 112) (stop := 120) (by omega) (by omega)) insertion order clean tall enough connected
  exact repairWindow05496Covered (member_in_census_extract index bound aligned (start := 120) (stop := 128) (by omega) (by omega)) insertion order clean tall enough connected

#print axioms upper_repair_geometry_block_042_covered
end FiniteTopology.R865TenTargetGeometry
