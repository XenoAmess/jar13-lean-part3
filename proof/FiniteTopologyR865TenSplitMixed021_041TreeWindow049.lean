module

public import FiniteTopologyR865TenSplitMixed021_041TreeData
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow048
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow047

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed021_041
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_013371 : ColourForcesClause fixedClauses [20, 15, 10] [19, 18, 17, 16, 0, 5] := by
  exact colour_tree_join 1 forces_013372 forces_013575
theorem forces_013269 : ColourForcesClause fixedClauses [20, 15, 10] [18, 17, 16, 0, 5] := by
  exact colour_tree_join 19 forces_013270 forces_013371
theorem forces_013163 : ColourForcesClause fixedClauses [20, 15, 10] [17, 16, 0, 5] := by
  exact colour_tree_join 18 forces_013164 forces_013269
theorem forces_013085 : ColourForcesClause fixedClauses [20, 15, 10] [16, 0, 5] := by
  exact colour_tree_join 17 forces_013086 forces_013163
theorem forces_013005 : ColourForcesClause fixedClauses [20, 15, 10] [0, 5] := by
  exact colour_tree_join 16 forces_013006 forces_013085
theorem forces_013639 : ColourForcesClause fixedClauses [16, 6, 7, 2, 1, 15, 10] [20, 0, 5] := by
  exact ColourTree.check_sound (.pivot 14 (.leaf 213) (.pivot 12 (.leaf 137) (.pivot 11 (.leaf 3) (.pivot 13 (.leaf 6) (.pivot 9 (.pivot 8 (.pivot 4 (.pivot 3 (.leaf 11) (.pivot 21 (.pivot 22 (.pivot 23 (.pivot 24 (.leaf 52) (.leaf 114)) (.leaf 86)) (.leaf 115)) (.leaf 28))) (.pivot 21 (.pivot 22 (.pivot 23 (.pivot 24 (.leaf 52) (.leaf 96)) (.leaf 109)) (.leaf 108)) (.leaf 127))) (.pivot 4 (.pivot 3 (.pivot 21 (.pivot 22 (.pivot 23 (.pivot 24 (.leaf 45) (.leaf 321)) (.leaf 91)) (.leaf 291)) (.leaf 59)) (.leaf 18)) (.leaf 75))) (.pivot 3 (.pivot 4 (.pivot 21 (.pivot 22 (.pivot 23 (.pivot 24 (.leaf 45) (.leaf 80)) (.leaf 318)) (.leaf 166)) (.leaf 322)) (.leaf 68)) (.leaf 79))))))) [16, 6, 7, 2, 1, 15, 10] [20, 0, 5] (by decide +kernel)
theorem forces_013697 : ColourForcesClause fixedClauses [17, 6, 7, 2, 1, 15, 10] [16, 20, 0, 5] := by
  exact ColourTree.check_sound (.pivot 13 (.leaf 244) (.pivot 12 (.leaf 243) (.pivot 11 (.leaf 58) (.pivot 3 (.pivot 4 (.pivot 8 (.pivot 9 (.leaf 11) (.pivot 14 (.leaf 245) (.pivot 21 (.pivot 22 (.pivot 23 (.pivot 24 (.leaf 45) (.leaf 80)) (.leaf 318)) (.leaf 166)) (.leaf 322)))) (.pivot 22 (.pivot 14 (.leaf 245) (.pivot 21 (.pivot 23 (.pivot 24 (.leaf 45) (.leaf 321)) (.leaf 91)) (.leaf 59))) (.leaf 163))) (.pivot 8 (.pivot 9 (.pivot 14 (.leaf 245) (.pivot 21 (.pivot 22 (.pivot 23 (.pivot 24 (.leaf 52) (.leaf 96)) (.leaf 109)) (.leaf 108)) (.leaf 127))) (.leaf 68)) (.leaf 75))) (.pivot 22 (.pivot 9 (.pivot 8 (.pivot 14 (.leaf 245) (.pivot 21 (.pivot 23 (.pivot 24 (.leaf 52) (.leaf 114)) (.leaf 86)) (.leaf 28))) (.leaf 18)) (.leaf 79)) (.leaf 115)))))) [17, 6, 7, 2, 1, 15, 10] [16, 20, 0, 5] (by decide +kernel)
theorem forces_013762 : ColourForcesClause fixedClauses [4, 3, 6, 7, 2, 1, 15, 10] [17, 16, 20, 0, 5] := by
  exact ColourTree.check_sound (.pivot 19 (.pivot 11 (.leaf 290) (.pivot 8 (.pivot 9 (.leaf 11) (.pivot 12 (.leaf 242) (.pivot 13 (.leaf 289) (.pivot 21 (.pivot 14 (.leaf 229) (.pivot 23 (.pivot 22 (.pivot 24 (.leaf 45) (.leaf 80)) (.leaf 166)) (.leaf 159))) (.leaf 172))))) (.pivot 22 (.pivot 13 (.leaf 239) (.pivot 12 (.leaf 242) (.pivot 24 (.pivot 21 (.pivot 23 (.leaf 45) (.leaf 91)) (.leaf 59)) (.leaf 175)))) (.leaf 163)))) (.pivot 18 (.pivot 12 (.leaf 240) (.pivot 9 (.pivot 8 (.leaf 11) (.pivot 14 (.leaf 257) (.pivot 11 (.leaf 54) (.pivot 22 (.pivot 24 (.pivot 21 (.pivot 23 (.leaf 45) (.leaf 91)) (.leaf 59)) (.leaf 175)) (.leaf 163))))) (.pivot 21 (.pivot 14 (.leaf 257) (.pivot 23 (.pivot 22 (.pivot 24 (.leaf 45) (.leaf 80)) (.leaf 166)) (.leaf 159))) (.leaf 172)))) (.pivot 8 (.pivot 9 (.leaf 11) (.pivot 21 (.pivot 23 (.pivot 22 (.pivot 24 (.leaf 45) (.leaf 80)) (.leaf 166)) (.leaf 159)) (.leaf 172))) (.pivot 9 (.pivot 22 (.pivot 24 (.pivot 21 (.pivot 23 (.leaf 45) (.leaf 91)) (.leaf 59)) (.leaf 175)) (.leaf 163)) (.pivot 21 (.pivot 22 (.pivot 23 (.pivot 24 (.leaf 45) (.leaf 80)) (.leaf 91)) (.leaf 163)) (.leaf 59)))))) [4, 3, 6, 7, 2, 1, 15, 10] [17, 16, 20, 0, 5] (by decide +kernel)

#print axioms forces_013371
#print axioms forces_013269
#print axioms forces_013163
#print axioms forces_013085
#print axioms forces_013005
#print axioms forces_013639
#print axioms forces_013697
#print axioms forces_013762
end FiniteTopology.R865TenTargetReplay.SplitMixed021_041
