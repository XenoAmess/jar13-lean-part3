module

public import FiniteTopologyR865TenUpperRepairFilteredCoverage
public import FiniteTopologyR865TallTargetFilteredBlock055
public import FiniteTopologyR865TallTargetFilteredBlock056
public import FiniteTopologyR865TallTargetFilteredBlock057
public import FiniteTopologyR865TallTargetFilteredBlock058
public import FiniteTopologyR865TallTargetFilteredBlock059
public import FiniteTopologyR865TallTargetFilteredBlock060
public import FiniteTopologyR865TallTargetFilteredBlock061

@[expose] public section
namespace FiniteTopology.R865TenTargetGeometry

open MaximalCensusReferee Topology ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem upper_repair_groups_055_to_061_covered {block : Array Rows} (present : block ∈ [eligible09Block055, eligible09Block056, eligible09Block057, eligible09Block058, eligible09Block059, eligible09Block060, eligible09Block061])
    {seed : Rows} (listed : seed ∈ block.toList) :
    CoversTallSeedExtensions originalTallTenRoster seed := by
  intro target insertion order clean tall enough conn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact upper_repair_geometry_block_055_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_056_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_057_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_058_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_059_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_060_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_061_covered listed insertion order clean tall enough conn

#print axioms upper_repair_groups_055_to_061_covered
end FiniteTopology.R865TenTargetGeometry
