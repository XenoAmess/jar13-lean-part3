module

public import FiniteTopologyR865TenUpperRepairFilteredCoverage
public import FiniteTopologyR865TallTargetFilteredBlock034
public import FiniteTopologyR865TallTargetFilteredBlock035
public import FiniteTopologyR865TallTargetFilteredBlock036
public import FiniteTopologyR865TallTargetFilteredBlock037
public import FiniteTopologyR865TallTargetFilteredBlock038
public import FiniteTopologyR865TallTargetFilteredBlock039
public import FiniteTopologyR865TallTargetFilteredBlock040

@[expose] public section
namespace FiniteTopology.R865TenTargetGeometry

open MaximalCensusReferee Topology ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem upper_repair_groups_034_to_040_covered {block : Array Rows} (present : block ∈ [eligible09Block034, eligible09Block035, eligible09Block036, eligible09Block037, eligible09Block038, eligible09Block039, eligible09Block040])
    {seed : Rows} (listed : seed ∈ block.toList) :
    CoversTallSeedExtensions originalTallTenRoster seed := by
  intro target insertion order clean tall enough conn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact upper_repair_geometry_block_034_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_035_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_036_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_037_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_038_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_039_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_040_covered listed insertion order clean tall enough conn

#print axioms upper_repair_groups_034_to_040_covered
end FiniteTopology.R865TenTargetGeometry
