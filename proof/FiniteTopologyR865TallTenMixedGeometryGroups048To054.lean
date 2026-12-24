module

public import FiniteTopologyR865TenUpperRepairFilteredCoverage
public import FiniteTopologyR865TallTargetFilteredBlock048
public import FiniteTopologyR865TallTargetFilteredBlock049
public import FiniteTopologyR865TallTargetFilteredBlock050
public import FiniteTopologyR865TallTargetFilteredBlock051
public import FiniteTopologyR865TallTargetFilteredBlock052
public import FiniteTopologyR865TallTargetFilteredBlock053
public import FiniteTopologyR865TallTargetFilteredBlock054

@[expose] public section
namespace FiniteTopology.R865TenTargetGeometry

open MaximalCensusReferee Topology ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem upper_repair_groups_048_to_054_covered {block : Array Rows} (present : block ∈ [eligible09Block048, eligible09Block049, eligible09Block050, eligible09Block051, eligible09Block052, eligible09Block053, eligible09Block054])
    {seed : Rows} (listed : seed ∈ block.toList) :
    CoversTallSeedExtensions originalTallTenRoster seed := by
  intro target insertion order clean tall enough conn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact upper_repair_geometry_block_048_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_049_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_050_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_051_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_052_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_053_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_054_covered listed insertion order clean tall enough conn

#print axioms upper_repair_groups_048_to_054_covered
end FiniteTopology.R865TenTargetGeometry
