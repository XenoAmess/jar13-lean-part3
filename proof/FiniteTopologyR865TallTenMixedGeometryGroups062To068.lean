module

public import FiniteTopologyR865TenUpperRepairFilteredCoverage
public import FiniteTopologyR865TallTargetFilteredBlock062
public import FiniteTopologyR865TallTargetFilteredBlock063
public import FiniteTopologyR865TallTargetFilteredBlock064
public import FiniteTopologyR865TallTargetFilteredBlock065
public import FiniteTopologyR865TallTargetFilteredBlock066
public import FiniteTopologyR865TallTargetFilteredBlock067
public import FiniteTopologyR865TallTargetFilteredBlock068

@[expose] public section
namespace FiniteTopology.R865TenTargetGeometry

open MaximalCensusReferee Topology ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem upper_repair_groups_062_to_068_covered {block : Array Rows} (present : block ∈ [eligible09Block062, eligible09Block063, eligible09Block064, eligible09Block065, eligible09Block066, eligible09Block067, eligible09Block068])
    {seed : Rows} (listed : seed ∈ block.toList) :
    CoversTallSeedExtensions originalTallTenRoster seed := by
  intro target insertion order clean tall enough conn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact upper_repair_geometry_block_062_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_063_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_064_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_065_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_066_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_067_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_068_covered listed insertion order clean tall enough conn

#print axioms upper_repair_groups_062_to_068_covered
end FiniteTopology.R865TenTargetGeometry
