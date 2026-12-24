module

public import FiniteTopologyR865TenSplitMixed021_041TreeData
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow049

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed021_041
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_013857 : ColourForcesClause fixedClauses [3, 6, 7, 2, 1, 15, 10] [4, 17, 16, 20, 0, 5] := by
  exact ColourTree.check_sound (.pivot 8 (.pivot 19 (.pivot 9 (.pivot 11 (.leaf 290) (.pivot 12 (.leaf 242) (.pivot 13 (.leaf 289) (.pivot 21 (.pivot 14 (.leaf 229) (.pivot 23 (.pivot 22 (.pivot 24 (.leaf 52) (.leaf 96)) (.leaf 108)) (.leaf 109))) (.leaf 127))))) (.leaf 68)) (.pivot 9 (.pivot 18 (.pivot 12 (.leaf 240) (.pivot 21 (.pivot 14 (.leaf 257) (.pivot 23 (.pivot 22 (.pivot 24 (.leaf 52) (.leaf 96)) (.leaf 108)) (.leaf 193))) (.leaf 127))) (.pivot 21 (.pivot 23 (.pivot 22 (.pivot 24 (.leaf 52) (.leaf 96)) (.leaf 108)) (.leaf 193)) (.leaf 196))) (.leaf 68))) (.leaf 75)) [3, 6, 7, 2, 1, 15, 10] [4, 17, 16, 20, 0, 5] (by decide +kernel)
theorem forces_013761 : ColourForcesClause fixedClauses [3, 6, 7, 2, 1, 15, 10] [17, 16, 20, 0, 5] := by
  exact colour_tree_join 4 forces_013762 forces_013857
theorem forces_013904 : ColourForcesClause fixedClauses [6, 7, 2, 1, 15, 10] [3, 17, 16, 20, 0, 5] := by
  exact ColourTree.check_sound (.pivot 22 (.pivot 19 (.pivot 21 (.pivot 13 (.leaf 239) (.pivot 11 (.leaf 241) (.pivot 12 (.leaf 242) (.pivot 24 (.pivot 23 (.pivot 14 (.leaf 229) (.pivot 8 (.pivot 9 (.leaf 52) (.leaf 79)) (.leaf 18))) (.leaf 86)) (.leaf 114))))) (.leaf 28)) (.pivot 21 (.pivot 18 (.pivot 12 (.leaf 240) (.pivot 24 (.pivot 23 (.pivot 14 (.leaf 228) (.pivot 8 (.pivot 9 (.leaf 52) (.leaf 79)) (.leaf 18))) (.leaf 86)) (.leaf 194))) (.pivot 24 (.pivot 23 (.pivot 8 (.pivot 9 (.leaf 52) (.leaf 79)) (.leaf 18)) (.leaf 86)) (.leaf 194))) (.leaf 28))) (.leaf 192)) [6, 7, 2, 1, 15, 10] [3, 17, 16, 20, 0, 5] (by decide +kernel)
theorem forces_013760 : ColourForcesClause fixedClauses [6, 7, 2, 1, 15, 10] [17, 16, 20, 0, 5] := by
  exact colour_tree_join 3 forces_013761 forces_013904
theorem forces_013696 : ColourForcesClause fixedClauses [6, 7, 2, 1, 15, 10] [16, 20, 0, 5] := by
  exact colour_tree_join 17 forces_013697 forces_013760
theorem forces_013638 : ColourForcesClause fixedClauses [6, 7, 2, 1, 15, 10] [20, 0, 5] := by
  exact colour_tree_join 16 forces_013639 forces_013696
theorem forces_013951 : ColourForcesClause fixedClauses [7, 2, 1, 15, 10] [6, 20, 0, 5] := by
  exact ColourTree.check_sound (.pivot 4 (.pivot 3 (.pivot 14 (.pivot 16 (.leaf 213) (.pivot 17 (.leaf 245) (.pivot 18 (.leaf 257) (.pivot 19 (.leaf 229) (.pivot 24 (.pivot 21 (.pivot 22 (.pivot 23 (.leaf 45) (.leaf 38)) (.leaf 37)) (.leaf 10)) (.leaf 123)))))) (.pivot 11 (.pivot 19 (.leaf 290) (.pivot 17 (.leaf 58) (.pivot 16 (.leaf 3) (.pivot 21 (.pivot 24 (.pivot 18 (.leaf 54) (.pivot 22 (.pivot 23 (.leaf 45) (.leaf 38)) (.leaf 37))) (.leaf 123)) (.leaf 10))))) (.pivot 12 (.pivot 17 (.leaf 243) (.pivot 21 (.pivot 22 (.pivot 13 (.pivot 19 (.leaf 239) (.pivot 18 (.leaf 238) (.pivot 16 (.leaf 6) (.pivot 23 (.pivot 24 (.leaf 45) (.leaf 123)) (.leaf 38))))) (.pivot 23 (.pivot 24 (.leaf 45) (.leaf 123)) (.leaf 38))) (.leaf 37)) (.leaf 10))) (.pivot 21 (.pivot 13 (.pivot 22 (.pivot 19 (.leaf 239) (.pivot 24 (.pivot 23 (.leaf 45) (.leaf 38)) (.leaf 319))) (.leaf 37)) (.pivot 24 (.pivot 22 (.pivot 23 (.leaf 45) (.leaf 38)) (.leaf 37)) (.leaf 319))) (.leaf 10))))) (.leaf 15)) (.pivot 22 (.pivot 17 (.pivot 12 (.leaf 243) (.leaf 94)) (.leaf 249)) (.leaf 37))) [7, 2, 1, 15, 10] [6, 20, 0, 5] (by decide +kernel)
theorem forces_013637 : ColourForcesClause fixedClauses [7, 2, 1, 15, 10] [20, 0, 5] := by
  exact colour_tree_join 6 forces_013638 forces_013951

#print axioms forces_013857
#print axioms forces_013761
#print axioms forces_013904
#print axioms forces_013760
#print axioms forces_013696
#print axioms forces_013638
#print axioms forces_013951
#print axioms forces_013637
end FiniteTopology.R865TenTargetReplay.SplitMixed021_041
