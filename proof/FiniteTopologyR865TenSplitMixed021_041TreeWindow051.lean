module

public import FiniteTopologyR865TenSplitMixed021_041TreeData
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow050
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow049

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed021_041
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_014040 : ColourForcesClause fixedClauses [2, 1, 15, 10] [7, 20, 0, 5] := by
  exact ColourTree.check_sound (.pivot 3 (.pivot 4 (.pivot 16 (.pivot 14 (.leaf 213) (.pivot 11 (.leaf 3) (.pivot 12 (.leaf 137) (.pivot 13 (.leaf 6) (.pivot 24 (.pivot 21 (.pivot 22 (.pivot 23 (.leaf 45) (.leaf 262)) (.leaf 87)) (.leaf 60)) (.leaf 179)))))) (.pivot 22 (.pivot 21 (.pivot 18 (.pivot 12 (.leaf 240) (.pivot 14 (.leaf 228) (.pivot 13 (.leaf 238) (.pivot 24 (.pivot 23 (.leaf 45) (.leaf 180)) (.leaf 179))))) (.pivot 17 (.pivot 13 (.leaf 244) (.pivot 23 (.pivot 24 (.leaf 45) (.leaf 179)) (.leaf 180))) (.pivot 24 (.pivot 23 (.leaf 45) (.leaf 180)) (.leaf 179)))) (.leaf 60)) (.leaf 87))) (.leaf 70)) (.pivot 21 (.pivot 16 (.pivot 6 (.pivot 11 (.leaf 3) (.leaf 81)) (.leaf 15)) (.leaf 19)) (.leaf 28))) [2, 1, 15, 10] [7, 20, 0, 5] (by decide +kernel)
theorem forces_013636 : ColourForcesClause fixedClauses [2, 1, 15, 10] [20, 0, 5] := by
  exact colour_tree_join 7 forces_013637 forces_014040
theorem forces_014099 : ColourForcesClause fixedClauses [1, 15, 10] [2, 20, 0, 5] := by
  exact ColourTree.check_sound (.pivot 6 (.pivot 21 (.pivot 16 (.pivot 11 (.leaf 3) (.pivot 7 (.pivot 12 (.leaf 137) (.pivot 22 (.pivot 13 (.leaf 6) (.pivot 14 (.leaf 250) (.pivot 8 (.pivot 9 (.pivot 23 (.pivot 24 (.leaf 52) (.leaf 118)) (.leaf 119)) (.leaf 49)) (.leaf 90)))) (.leaf 92))) (.leaf 21))) (.pivot 7 (.pivot 8 (.pivot 9 (.pivot 17 (.pivot 13 (.leaf 244) (.pivot 11 (.leaf 58) (.pivot 12 (.leaf 243) (.pivot 23 (.pivot 22 (.pivot 24 (.leaf 52) (.leaf 118)) (.leaf 92)) (.leaf 119))))) (.pivot 22 (.pivot 18 (.pivot 12 (.leaf 240) (.pivot 23 (.pivot 24 (.leaf 52) (.leaf 118)) (.leaf 190))) (.pivot 19 (.pivot 13 (.leaf 239) (.pivot 23 (.pivot 24 (.leaf 52) (.leaf 118)) (.leaf 190))) (.pivot 23 (.pivot 24 (.leaf 52) (.leaf 118)) (.leaf 190)))) (.leaf 92))) (.leaf 49)) (.leaf 317)) (.leaf 21))) (.leaf 53)) (.leaf 47)) [1, 15, 10] [2, 20, 0, 5] (by decide +kernel)
theorem forces_013635 : ColourForcesClause fixedClauses [1, 15, 10] [20, 0, 5] := by
  exact colour_tree_join 2 forces_013636 forces_014099
theorem forces_014168 : ColourForcesClause fixedClauses [15, 10] [1, 20, 0, 5] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 9 (.pivot 6 (.pivot 8 (.pivot 16 (.pivot 14 (.leaf 250) (.pivot 11 (.leaf 3) (.pivot 12 (.leaf 137) (.pivot 21 (.pivot 13 (.leaf 6) (.pivot 24 (.pivot 22 (.pivot 23 (.leaf 52) (.leaf 104)) (.leaf 105)) (.leaf 103))) (.leaf 74))))) (.pivot 17 (.pivot 11 (.leaf 58) (.pivot 12 (.leaf 243) (.pivot 21 (.pivot 22 (.pivot 13 (.leaf 297) (.pivot 23 (.pivot 24 (.leaf 52) (.leaf 103)) (.leaf 104))) (.leaf 105)) (.leaf 74)))) (.pivot 21 (.pivot 22 (.pivot 24 (.pivot 23 (.leaf 52) (.leaf 104)) (.leaf 195)) (.leaf 105)) (.leaf 74)))) (.leaf 4)) (.leaf 0)) (.pivot 22 (.pivot 2 (.pivot 17 (.pivot 12 (.leaf 243) (.leaf 73)) (.leaf 316)) (.leaf 49)) (.leaf 69))) (.leaf 71)) [15, 10] [1, 20, 0, 5] (by decide +kernel)
theorem forces_013634 : ColourForcesClause fixedClauses [15, 10] [20, 0, 5] := by
  exact colour_tree_join 1 forces_013635 forces_014168
theorem forces_013004 : ColourForcesClause fixedClauses [15, 10] [0, 5] := by
  exact colour_tree_join 20 forces_013005 forces_013634
theorem forces_014233 : ColourForcesClause fixedClauses [21, 6, 7, 2, 1, 20, 10] [15, 0, 5] := by
  exact ColourTree.check_sound (.pivot 14 (.leaf 170) (.pivot 13 (.leaf 7) (.pivot 11 (.leaf 12) (.pivot 12 (.leaf 13) (.pivot 9 (.pivot 8 (.pivot 4 (.pivot 3 (.leaf 11) (.pivot 16 (.pivot 17 (.pivot 18 (.pivot 19 (.leaf 35) (.leaf 206)) (.leaf 208)) (.leaf 210)) (.leaf 188))) (.pivot 16 (.pivot 17 (.pivot 18 (.pivot 19 (.leaf 35) (.leaf 205)) (.leaf 204)) (.leaf 209)) (.leaf 315))) (.pivot 4 (.pivot 3 (.pivot 16 (.pivot 17 (.pivot 18 (.pivot 19 (.leaf 14) (.leaf 200)) (.leaf 201)) (.leaf 212)) (.leaf 146)) (.leaf 18)) (.leaf 75))) (.pivot 16 (.pivot 18 (.pivot 3 (.pivot 4 (.pivot 17 (.pivot 19 (.leaf 14) (.leaf 199)) (.leaf 235)) (.leaf 68)) (.leaf 79)) (.leaf 198)) (.leaf 293))))))) [21, 6, 7, 2, 1, 20, 10] [15, 0, 5] (by decide +kernel)

#print axioms forces_014040
#print axioms forces_013636
#print axioms forces_014099
#print axioms forces_013635
#print axioms forces_014168
#print axioms forces_013634
#print axioms forces_013004
#print axioms forces_014233
end FiniteTopology.R865TenTargetReplay.SplitMixed021_041
