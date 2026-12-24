module

public import FiniteTopologyR865TenSplitMixed037_093TreeData
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow054
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow048

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed037_093
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_014228 : ColourForcesClause fixedClauses [12, 0] [6, 17, 5, 11] := by
  exact ColourTree.check_sound (.pivot 18 (.pivot 15 (.pivot 13 (.pivot 19 (.leaf 13) (.pivot 14 (.pivot 22 (.leaf 115) (.pivot 20 (.leaf 114) (.pivot 16 (.pivot 21 (.leaf 35) (.pivot 7 (.pivot 9 (.pivot 8 (.pivot 10 (.leaf 177) (.leaf 148)) (.leaf 12)) (.leaf 93)) (.leaf 11))) (.leaf 63)))) (.leaf 64))) (.pivot 20 (.pivot 21 (.leaf 35) (.leaf 195)) (.leaf 112))) (.pivot 8 (.pivot 22 (.pivot 13 (.leaf 339) (.pivot 20 (.pivot 19 (.pivot 21 (.pivot 16 (.leaf 208) (.pivot 14 (.leaf 210) (.pivot 7 (.pivot 10 (.pivot 9 (.leaf 131) (.leaf 2)) (.leaf 26)) (.leaf 1)))) (.leaf 41)) (.leaf 7)) (.leaf 112))) (.leaf 129)) (.pivot 22 (.pivot 19 (.pivot 20 (.pivot 16 (.leaf 208) (.leaf 27)) (.leaf 97)) (.leaf 10)) (.leaf 28)))) (.leaf 45)) [12, 0] [6, 17, 5, 11] (by decide +kernel)
theorem forces_014162 : ColourForcesClause fixedClauses [12, 0] [17, 5, 11] := by
  exact colour_tree_join 6 forces_014163 forces_014228
theorem forces_014289 : ColourForcesClause fixedClauses [0] [12, 17, 5, 11] := by
  exact ColourTree.check_sound (.pivot 6 (.pivot 18 (.pivot 8 (.pivot 21 (.pivot 22 (.leaf 52) (.pivot 20 (.leaf 40) (.pivot 7 (.leaf 58) (.leaf 88)))) (.pivot 7 (.pivot 10 (.pivot 19 (.leaf 36) (.pivot 20 (.leaf 40) (.pivot 9 (.pivot 22 (.leaf 57) (.pivot 16 (.pivot 13 (.pivot 14 (.pivot 15 (.leaf 177) (.leaf 10)) (.leaf 64)) (.leaf 7)) (.leaf 63))) (.leaf 93)))) (.leaf 317)) (.leaf 66))) (.pivot 19 (.pivot 7 (.leaf 36) (.pivot 22 (.pivot 21 (.pivot 20 (.pivot 10 (.leaf 51) (.pivot 9 (.leaf 47) (.pivot 15 (.pivot 13 (.pivot 14 (.pivot 16 (.leaf 56) (.leaf 48)) (.leaf 30)) (.leaf 1)) (.leaf 8)))) (.leaf 88)) (.leaf 66)) (.leaf 75))) (.leaf 12))) (.leaf 38)) (.leaf 32)) [0] [12, 17, 5, 11] (by decide +kernel)
theorem forces_014161 : ColourForcesClause fixedClauses [0] [17, 5, 11] := by
  exact colour_tree_join 12 forces_014162 forces_014289
theorem forces_012563 : ColourForcesClause fixedClauses [0] [5, 11] := by
  exact colour_tree_join 17 forces_012564 forces_014161
theorem forces_009479 : ColourForcesClause fixedClauses [0] [11] := by
  exact colour_tree_join 5 forces_009480 forces_012563
theorem forces_014351 : ColourForcesClause fixedClauses [18, 6, 12, 17, 5] [0, 11] := by
  exact ColourTree.check_sound (.leaf 45) [18, 6, 12, 17, 5] [0, 11] (by decide +kernel)
theorem forces_014354 : ColourForcesClause fixedClauses [14, 13, 6, 12, 17, 5] [18, 0, 11] := by
  exact ColourTree.check_sound (.pivot 10 (.leaf 86) (.pivot 15 (.pivot 9 (.leaf 5) (.pivot 7 (.leaf 3) (.pivot 8 (.leaf 6) (.pivot 16 (.pivot 19 (.leaf 329) (.pivot 20 (.leaf 155) (.pivot 22 (.leaf 154) (.pivot 21 (.leaf 281) (.leaf 131))))) (.pivot 19 (.leaf 329) (.pivot 20 (.leaf 155) (.pivot 21 (.leaf 281) (.pivot 22 (.leaf 154) (.leaf 131))))))))) (.pivot 16 (.pivot 9 (.leaf 5) (.pivot 7 (.leaf 3) (.pivot 8 (.leaf 6) (.pivot 2 (.pivot 19 (.leaf 335) (.pivot 20 (.leaf 155) (.pivot 22 (.leaf 282) (.pivot 21 (.leaf 281) (.leaf 131))))) (.leaf 334))))) (.pivot 19 (.leaf 335) (.pivot 20 (.leaf 155) (.pivot 1 (.pivot 2 (.pivot 22 (.leaf 282) (.pivot 21 (.leaf 281) (.pivot 3 (.pivot 4 (.pivot 7 (.leaf 3) (.pivot 8 (.leaf 6) (.pivot 9 (.leaf 5) (.leaf 131)))) (.leaf 74)) (.leaf 31)))) (.leaf 76)) (.leaf 77))))))) [14, 13, 6, 12, 17, 5] [18, 0, 11] (by decide +kernel)

#print axioms forces_014228
#print axioms forces_014162
#print axioms forces_014289
#print axioms forces_014161
#print axioms forces_012563
#print axioms forces_009479
#print axioms forces_014351
#print axioms forces_014354
end FiniteTopology.R865TenTargetReplay.SplitMixed037_093
