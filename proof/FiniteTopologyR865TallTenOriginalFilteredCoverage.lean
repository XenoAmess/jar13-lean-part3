module

public import FiniteTopologyR865EligibleCensus09Complete
public import FiniteTopologyR865TenGeometryFirstEightBaseBlocks
public import FiniteTopologyR865TallTenMixedGeometryGroups008To014
public import FiniteTopologyR865TallTenMixedGeometryGroups015To021
public import FiniteTopologyR865TallTenMixedGeometryGroups022To026
public import FiniteTopologyR865TallTenMixedGeometryGroups027To033
public import FiniteTopologyR865TallTenMixedGeometryGroups034To040
public import FiniteTopologyR865TallTenMixedGeometryGroups041To047
public import FiniteTopologyR865TallTenMixedGeometryGroups048To054
public import FiniteTopologyR865TallTenMixedGeometryGroups055To061
public import FiniteTopologyR865TallTenMixedGeometryGroups062To068

@[expose] public section
namespace FiniteTopology.R865TenTargetGeometry

open MaximalCensusReferee Topology ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 80000

universe u

theorem covers_original_tall_ten_roster_filtered :
    ∀ (Q : Type u) [PartialOrder Q] [Fintype Q] [DecidableEq Q],
      Fintype.card Q = 10 → orderComponentCount Q = 1 → NoBeat Q → ¬ HeightLEOne Q →
      3 ≤ (maxima Q).card → RecognizedTarget originalTallTenRoster (P := Q) := by
  apply coverageOfNoDownPriorOfExtensions coversNoDown09
  intro seed listed _
  change seed ∈ ((eligible09Blocks.toList.flatMap Array.toList).toArray) at listed
  obtain ⟨block, present, contains⟩ := List.mem_flatMap.mp (List.mem_toArray.mp listed)
  change block ∈ ([eligible09Block000, eligible09Block001, eligible09Block002, eligible09Block003, eligible09Block004, eligible09Block005, eligible09Block006, eligible09Block007] ++ ([eligible09Block008, eligible09Block009, eligible09Block010, eligible09Block011, eligible09Block012, eligible09Block013, eligible09Block014] ++ ([eligible09Block015, eligible09Block016, eligible09Block017, eligible09Block018, eligible09Block019, eligible09Block020, eligible09Block021] ++ ([eligible09Block022, eligible09Block023, eligible09Block024, eligible09Block025, eligible09Block026] ++ ([eligible09Block027, eligible09Block028, eligible09Block029, eligible09Block030, eligible09Block031, eligible09Block032, eligible09Block033] ++ ([eligible09Block034, eligible09Block035, eligible09Block036, eligible09Block037, eligible09Block038, eligible09Block039, eligible09Block040] ++ ([eligible09Block041, eligible09Block042, eligible09Block043, eligible09Block044, eligible09Block045, eligible09Block046, eligible09Block047] ++ ([eligible09Block048, eligible09Block049, eligible09Block050, eligible09Block051, eligible09Block052, eligible09Block053, eligible09Block054] ++ ([eligible09Block055, eligible09Block056, eligible09Block057, eligible09Block058, eligible09Block059, eligible09Block060, eligible09Block061] ++ [eligible09Block062, eligible09Block063, eligible09Block064, eligible09Block065, eligible09Block066, eligible09Block067, eligible09Block068]))))))))) at present
  intro target insertion order clean tall enough conn
  rcases List.mem_append.mp present with here | present
  · exact (first_eight_geometry_blocks here contains).covers_extensions insertion order clean tall enough conn
  rcases List.mem_append.mp present with here | present
  · exact upper_repair_groups_008_to_014_covered here contains insertion order clean tall enough conn
  rcases List.mem_append.mp present with here | present
  · exact upper_repair_groups_015_to_021_covered here contains insertion order clean tall enough conn
  rcases List.mem_append.mp present with here | present
  · exact upper_repair_groups_022_to_026_covered here contains insertion order clean tall enough conn
  rcases List.mem_append.mp present with here | present
  · exact upper_repair_groups_027_to_033_covered here contains insertion order clean tall enough conn
  rcases List.mem_append.mp present with here | present
  · exact upper_repair_groups_034_to_040_covered here contains insertion order clean tall enough conn
  rcases List.mem_append.mp present with here | present
  · exact upper_repair_groups_041_to_047_covered here contains insertion order clean tall enough conn
  rcases List.mem_append.mp present with here | present
  · exact upper_repair_groups_048_to_054_covered here contains insertion order clean tall enough conn
  rcases List.mem_append.mp present with here | present
  · exact upper_repair_groups_055_to_061_covered here contains insertion order clean tall enough conn
  exact upper_repair_groups_062_to_068_covered present contains insertion order clean tall enough conn

#print axioms covers_original_tall_ten_roster_filtered
end FiniteTopology.R865TenTargetGeometry
