module

public import FiniteTopologyR865TenUpperRepairFilteredCoverage
public import FiniteTopologyR865TallTargetFilteredBlock041
public import FiniteTopologyR865TallTargetFilteredBlock042
public import FiniteTopologyR865TallTargetFilteredBlock043
public import FiniteTopologyR865TallTargetFilteredBlock044
public import FiniteTopologyR865TallTargetFilteredBlock045
public import FiniteTopologyR865TallTargetFilteredBlock046
public import FiniteTopologyR865TallTargetFilteredBlock047

@[expose] public section
namespace FiniteTopology.R865TenTargetGeometry

open MaximalCensusReferee Topology ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem upper_repair_groups_041_to_047_covered {block : Array Rows} (present : block ∈ [eligible09Block041, eligible09Block042, eligible09Block043, eligible09Block044, eligible09Block045, eligible09Block046, eligible09Block047])
    {seed : Rows} (listed : seed ∈ block.toList) :
    CoversTallSeedExtensions originalTallTenRoster seed := by
  intro target insertion order clean tall enough conn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact upper_repair_geometry_block_041_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_042_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_043_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_044_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_045_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_046_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_047_covered listed insertion order clean tall enough conn

#print axioms upper_repair_groups_041_to_047_covered
end FiniteTopology.R865TenTargetGeometry
