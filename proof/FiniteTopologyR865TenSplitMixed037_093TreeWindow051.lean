module

public import FiniteTopologyR865TenSplitMixed037_093TreeData
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow050

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed037_093
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_013108 : ColourForcesClause fixedClauses [6, 18, 17, 0] [8, 12, 5, 11] := by
  exact colour_tree_join 7 forces_013109 forces_013182
theorem forces_012972 : ColourForcesClause fixedClauses [6, 18, 17, 0] [12, 5, 11] := by
  exact colour_tree_join 8 forces_012973 forces_013108
theorem forces_013313 : ColourForcesClause fixedClauses [18, 17, 0] [6, 12, 5, 11] := by
  exact ColourTree.check_sound (.leaf 32) [18, 17, 0] [6, 12, 5, 11] (by decide +kernel)
theorem forces_012971 : ColourForcesClause fixedClauses [18, 17, 0] [12, 5, 11] := by
  exact colour_tree_join 6 forces_012972 forces_013313
theorem forces_012565 : ColourForcesClause fixedClauses [18, 17, 0] [5, 11] := by
  exact colour_tree_join 12 forces_012566 forces_012971
theorem forces_013317 : ColourForcesClause fixedClauses [8, 6, 12, 17, 0] [18, 5, 11] := by
  exact ColourTree.check_sound (.pivot 13 (.leaf 6) (.pivot 7 (.pivot 15 (.leaf 9) (.pivot 14 (.leaf 90) (.pivot 16 (.leaf 92) (.pivot 10 (.pivot 9 (.pivot 4 (.pivot 19 (.leaf 277) (.pivot 20 (.leaf 136) (.pivot 21 (.leaf 315) (.pivot 22 (.leaf 134) (.leaf 56))))) (.pivot 1 (.pivot 19 (.leaf 20) (.pivot 20 (.leaf 159) (.pivot 21 (.leaf 289) (.pivot 22 (.leaf 200) (.leaf 56))))) (.pivot 2 (.pivot 3 (.pivot 19 (.leaf 60) (.pivot 20 (.leaf 158) (.pivot 21 (.leaf 100) (.pivot 22 (.leaf 162) (.leaf 56))))) (.pivot 19 (.leaf 61) (.pivot 20 (.leaf 158) (.pivot 21 (.leaf 341) (.pivot 22 (.leaf 162) (.leaf 56)))))) (.pivot 3 (.pivot 19 (.leaf 60) (.pivot 20 (.leaf 199) (.pivot 21 (.leaf 100) (.pivot 22 (.leaf 201) (.leaf 56))))) (.leaf 53))))) (.leaf 2)) (.leaf 26))))) (.leaf 1))) [8, 6, 12, 17, 0] [18, 5, 11] (by decide +kernel)
theorem forces_013382 : ColourForcesClause fixedClauses [6, 12, 17, 0] [8, 18, 5, 11] := by
  exact ColourTree.check_sound (.pivot 15 (.pivot 13 (.pivot 14 (.pivot 10 (.leaf 86) (.pivot 7 (.leaf 3) (.pivot 16 (.pivot 9 (.leaf 5) (.pivot 21 (.pivot 4 (.leaf 122) (.pivot 2 (.leaf 308) (.pivot 1 (.leaf 289) (.pivot 3 (.leaf 100) (.leaf 71))))) (.pivot 19 (.pivot 4 (.leaf 87) (.pivot 1 (.leaf 20) (.pivot 2 (.leaf 61) (.pivot 3 (.leaf 60) (.leaf 71))))) (.pivot 20 (.pivot 22 (.pivot 1 (.leaf 159) (.pivot 2 (.leaf 158) (.pivot 3 (.leaf 139) (.pivot 4 (.leaf 134) (.leaf 71))))) (.pivot 1 (.leaf 159) (.pivot 2 (.leaf 158) (.pivot 3 (.leaf 141) (.pivot 4 (.leaf 136) (.leaf 71)))))) (.pivot 22 (.pivot 1 (.leaf 163) (.pivot 2 (.leaf 162) (.pivot 3 (.leaf 139) (.pivot 4 (.leaf 134) (.leaf 71))))) (.leaf 131)))))) (.leaf 48)))) (.leaf 30)) (.leaf 65)) (.pivot 16 (.pivot 13 (.pivot 14 (.pivot 10 (.leaf 86) (.leaf 26)) (.leaf 30)) (.leaf 65)) (.leaf 27))) [6, 12, 17, 0] [8, 18, 5, 11] (by decide +kernel)
theorem forces_013316 : ColourForcesClause fixedClauses [6, 12, 17, 0] [18, 5, 11] := by
  exact colour_tree_join 8 forces_013317 forces_013382

#print axioms forces_013108
#print axioms forces_012972
#print axioms forces_013313
#print axioms forces_012971
#print axioms forces_012565
#print axioms forces_013317
#print axioms forces_013382
#print axioms forces_013316
end FiniteTopology.R865TenTargetReplay.SplitMixed037_093
