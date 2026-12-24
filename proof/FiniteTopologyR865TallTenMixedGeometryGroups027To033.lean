module

public import FiniteTopologyR865TenUpperRepairFilteredCoverage
public import FiniteTopologyR865TallTargetFilteredBlock027
public import FiniteTopologyR865TallTargetFilteredBlock028
public import FiniteTopologyR865TallTargetFilteredBlock029
public import FiniteTopologyR865TallTargetFilteredBlock030
public import FiniteTopologyR865TallTargetFilteredBlock031
public import FiniteTopologyR865TallTargetFilteredBlock032
public import FiniteTopologyR865TallTargetFilteredBlock033

@[expose] public section
namespace FiniteTopology.R865TenTargetGeometry

open MaximalCensusReferee Topology ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem upper_repair_groups_027_to_033_covered {block : Array Rows} (present : block ∈ [eligible09Block027, eligible09Block028, eligible09Block029, eligible09Block030, eligible09Block031, eligible09Block032, eligible09Block033])
    {seed : Rows} (listed : seed ∈ block.toList) :
    CoversTallSeedExtensions originalTallTenRoster seed := by
  intro target insertion order clean tall enough conn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact upper_repair_geometry_block_027_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_028_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_029_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_030_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_031_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_032_covered listed insertion order clean tall enough conn
  · exact upper_repair_geometry_block_033_covered listed insertion order clean tall enough conn

#print axioms upper_repair_groups_027_to_033_covered
end FiniteTopology.R865TenTargetGeometry
