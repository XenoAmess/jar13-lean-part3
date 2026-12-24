module

public import FiniteTopologyR865TenSplitMixed037_093TreeData
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow053
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow051

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed037_093
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_014105 : ColourForcesClause fixedClauses [6, 17, 0] [20, 19, 12, 18, 5, 11] := by
  exact ColourTree.check_sound (.pivot 8 (.pivot 7 (.pivot 10 (.pivot 9 (.pivot 22 (.pivot 21 (.pivot 2 (.leaf 162) (.pivot 16 (.pivot 1 (.leaf 200) (.pivot 13 (.pivot 14 (.pivot 3 (.leaf 100) (.pivot 4 (.leaf 122) (.pivot 15 (.leaf 177) (.leaf 78)))) (.leaf 210)) (.leaf 13))) (.leaf 208))) (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 177) (.leaf 208)) (.leaf 35)) (.leaf 210)) (.leaf 13))) (.pivot 21 (.pivot 16 (.pivot 13 (.pivot 14 (.pivot 15 (.leaf 177) (.leaf 78)) (.leaf 210)) (.leaf 13)) (.leaf 208)) (.pivot 13 (.pivot 16 (.pivot 14 (.pivot 15 (.leaf 177) (.leaf 35)) (.leaf 210)) (.leaf 208)) (.leaf 13)))) (.leaf 119)) (.leaf 209)) (.leaf 120)) (.leaf 37)) [6, 17, 0] [20, 19, 12, 18, 5, 11] (by decide +kernel)
theorem forces_014019 : ColourForcesClause fixedClauses [6, 17, 0] [19, 12, 18, 5, 11] := by
  exact colour_tree_join 20 forces_014020 forces_014105
theorem forces_013791 : ColourForcesClause fixedClauses [6, 17, 0] [12, 18, 5, 11] := by
  exact colour_tree_join 19 forces_013792 forces_014019
theorem forces_014160 : ColourForcesClause fixedClauses [17, 0] [6, 12, 18, 5, 11] := by
  exact ColourTree.check_sound (.leaf 32) [17, 0] [6, 12, 18, 5, 11] (by decide +kernel)
theorem forces_013790 : ColourForcesClause fixedClauses [17, 0] [12, 18, 5, 11] := by
  exact colour_tree_join 6 forces_013791 forces_014160
theorem forces_013314 : ColourForcesClause fixedClauses [17, 0] [18, 5, 11] := by
  exact colour_tree_join 12 forces_013315 forces_013790
theorem forces_012564 : ColourForcesClause fixedClauses [17, 0] [5, 11] := by
  exact colour_tree_join 18 forces_012565 forces_013314
theorem forces_014163 : ColourForcesClause fixedClauses [6, 12, 0] [17, 5, 11] := by
  exact ColourTree.check_sound (.pivot 8 (.pivot 18 (.pivot 13 (.leaf 6) (.pivot 19 (.leaf 113) (.leaf 7))) (.pivot 13 (.leaf 6) (.pivot 14 (.leaf 90) (.pivot 10 (.pivot 7 (.pivot 9 (.pivot 16 (.leaf 92) (.pivot 15 (.leaf 9) (.pivot 22 (.pivot 19 (.pivot 21 (.pivot 20 (.leaf 131) (.leaf 112)) (.leaf 41)) (.leaf 7)) (.leaf 109)))) (.leaf 2)) (.leaf 1)) (.leaf 218))))) (.pivot 15 (.pivot 13 (.pivot 18 (.pivot 14 (.pivot 7 (.leaf 3) (.pivot 19 (.leaf 13) (.leaf 11))) (.leaf 30)) (.pivot 14 (.pivot 10 (.leaf 86) (.pivot 16 (.pivot 7 (.leaf 3) (.pivot 9 (.leaf 5) (.pivot 22 (.pivot 19 (.pivot 20 (.pivot 21 (.leaf 56) (.leaf 66)) (.leaf 88)) (.leaf 11)) (.leaf 75)))) (.leaf 48))) (.leaf 30))) (.leaf 65)) (.pivot 7 (.pivot 13 (.leaf 3) (.leaf 65)) (.leaf 8)))) [6, 12, 0] [17, 5, 11] (by decide +kernel)

#print axioms forces_014105
#print axioms forces_014019
#print axioms forces_013791
#print axioms forces_014160
#print axioms forces_013790
#print axioms forces_013314
#print axioms forces_012564
#print axioms forces_014163
end FiniteTopology.R865TenTargetReplay.SplitMixed037_093
