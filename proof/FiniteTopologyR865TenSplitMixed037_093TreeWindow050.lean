module

public import FiniteTopologyR865TenSplitMixed037_093TreeData
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow048
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow049

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed037_093
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_012566 : ColourForcesClause fixedClauses [12, 18, 17, 0] [5, 11] := by
  exact colour_tree_join 6 forces_012567 forces_012614
theorem forces_012974 : ColourForcesClause fixedClauses [7, 8, 6, 18, 17, 0] [12, 5, 11] := by
  exact ColourTree.check_sound (.pivot 2 (.leaf 311) (.pivot 1 (.leaf 267) (.pivot 4 (.leaf 338) (.pivot 3 (.leaf 140) (.pivot 10 (.pivot 9 (.pivot 21 (.leaf 47) (.pivot 19 (.leaf 36) (.pivot 20 (.leaf 40) (.pivot 22 (.leaf 57) (.leaf 39))))) (.pivot 19 (.leaf 36) (.pivot 20 (.leaf 40) (.pivot 21 (.leaf 51) (.pivot 22 (.leaf 57) (.leaf 39)))))) (.pivot 9 (.pivot 21 (.leaf 47) (.pivot 19 (.leaf 36) (.pivot 20 (.leaf 40) (.pivot 22 (.leaf 57) (.leaf 39))))) (.pivot 13 (.pivot 14 (.pivot 21 (.leaf 58) (.pivot 19 (.leaf 36) (.pivot 20 (.leaf 40) (.pivot 16 (.pivot 22 (.leaf 57) (.leaf 39)) (.leaf 46))))) (.leaf 218)) (.leaf 2)))))))) [7, 8, 6, 18, 17, 0] [12, 5, 11] (by decide +kernel)
theorem forces_013027 : ColourForcesClause fixedClauses [8, 6, 18, 17, 0] [7, 12, 5, 11] := by
  exact ColourTree.check_sound (.pivot 10 (.pivot 1 (.leaf 316) (.pivot 2 (.leaf 309) (.pivot 4 (.leaf 133) (.pivot 9 (.pivot 21 (.leaf 47) (.pivot 20 (.leaf 40) (.pivot 19 (.leaf 107) (.pivot 22 (.leaf 57) (.pivot 3 (.leaf 138) (.leaf 39)))))) (.pivot 13 (.pivot 14 (.pivot 3 (.leaf 137) (.pivot 20 (.leaf 40) (.pivot 16 (.pivot 21 (.leaf 51) (.pivot 19 (.leaf 108) (.pivot 22 (.leaf 57) (.leaf 39)))) (.leaf 46)))) (.leaf 219)) (.leaf 1)))))) (.pivot 1 (.leaf 316) (.pivot 13 (.pivot 9 (.pivot 2 (.leaf 310) (.pivot 4 (.leaf 338) (.pivot 3 (.leaf 138) (.pivot 20 (.leaf 40) (.pivot 16 (.pivot 21 (.leaf 47) (.pivot 14 (.pivot 19 (.leaf 107) (.pivot 22 (.leaf 57) (.leaf 39))) (.leaf 218))) (.leaf 213)))))) (.pivot 2 (.leaf 346) (.pivot 14 (.pivot 4 (.leaf 338) (.pivot 16 (.pivot 3 (.leaf 337) (.pivot 15 (.pivot 21 (.leaf 59) (.pivot 19 (.leaf 113) (.pivot 20 (.leaf 40) (.pivot 22 (.leaf 57) (.leaf 39))))) (.leaf 8))) (.leaf 46))) (.leaf 218)))) (.leaf 1)))) [8, 6, 18, 17, 0] [7, 12, 5, 11] (by decide +kernel)
theorem forces_012973 : ColourForcesClause fixedClauses [8, 6, 18, 17, 0] [12, 5, 11] := by
  exact colour_tree_join 7 forces_012974 forces_013027
theorem forces_013109 : ColourForcesClause fixedClauses [7, 6, 18, 17, 0] [8, 12, 5, 11] := by
  exact ColourTree.check_sound (.pivot 2 (.leaf 311) (.pivot 10 (.pivot 1 (.leaf 267) (.pivot 9 (.pivot 3 (.leaf 138) (.pivot 4 (.leaf 133) (.pivot 15 (.pivot 21 (.leaf 47) (.pivot 19 (.leaf 36) (.pivot 20 (.leaf 123) (.pivot 22 (.leaf 126) (.leaf 39))))) (.leaf 15)))) (.pivot 14 (.pivot 4 (.leaf 133) (.pivot 15 (.pivot 3 (.leaf 140) (.pivot 19 (.leaf 36) (.pivot 20 (.leaf 123) (.pivot 16 (.pivot 21 (.leaf 51) (.pivot 22 (.leaf 126) (.leaf 39))) (.leaf 46))))) (.leaf 15))) (.leaf 30)))) (.pivot 15 (.pivot 1 (.leaf 267) (.pivot 14 (.pivot 13 (.pivot 4 (.leaf 135) (.pivot 3 (.leaf 140) (.pivot 16 (.pivot 9 (.pivot 19 (.leaf 36) (.pivot 20 (.leaf 124) (.pivot 21 (.leaf 47) (.pivot 22 (.leaf 127) (.leaf 39))))) (.pivot 19 (.leaf 36) (.pivot 20 (.leaf 125) (.pivot 21 (.leaf 58) (.pivot 22 (.leaf 128) (.leaf 39)))))) (.leaf 48)))) (.leaf 65)) (.leaf 30))) (.leaf 26)))) [7, 6, 18, 17, 0] [8, 12, 5, 11] (by decide +kernel)
theorem forces_013183 : ColourForcesClause fixedClauses [10, 6, 18, 17, 0] [7, 8, 12, 5, 11] := by
  exact ColourTree.check_sound (.pivot 9 (.pivot 2 (.leaf 309) (.pivot 15 (.pivot 14 (.pivot 13 (.pivot 20 (.leaf 123) (.pivot 4 (.leaf 132) (.pivot 1 (.leaf 287) (.pivot 3 (.leaf 137) (.pivot 16 (.pivot 19 (.leaf 107) (.pivot 21 (.leaf 47) (.pivot 22 (.leaf 126) (.leaf 39)))) (.leaf 48)))))) (.leaf 1)) (.leaf 30)) (.leaf 8))) (.pivot 15 (.pivot 14 (.pivot 13 (.pivot 2 (.leaf 309) (.pivot 4 (.leaf 133) (.pivot 1 (.leaf 288) (.pivot 16 (.pivot 3 (.leaf 137) (.pivot 19 (.leaf 108) (.pivot 20 (.leaf 123) (.pivot 21 (.leaf 51) (.pivot 22 (.leaf 126) (.leaf 39)))))) (.leaf 46))))) (.leaf 1)) (.leaf 30)) (.leaf 8))) [10, 6, 18, 17, 0] [7, 8, 12, 5, 11] (by decide +kernel)
theorem forces_013234 : ColourForcesClause fixedClauses [6, 18, 17, 0] [10, 7, 8, 12, 5, 11] := by
  exact ColourTree.check_sound (.pivot 15 (.pivot 13 (.pivot 14 (.pivot 9 (.pivot 20 (.leaf 124) (.pivot 16 (.pivot 21 (.leaf 47) (.pivot 22 (.leaf 127) (.pivot 19 (.leaf 107) (.pivot 1 (.leaf 287) (.pivot 2 (.leaf 310) (.pivot 3 (.leaf 138) (.pivot 4 (.leaf 132) (.leaf 39)))))))) (.leaf 48))) (.pivot 16 (.pivot 21 (.pivot 4 (.leaf 122) (.pivot 2 (.leaf 308) (.pivot 1 (.leaf 289) (.pivot 3 (.leaf 100) (.leaf 71))))) (.pivot 19 (.pivot 4 (.leaf 87) (.pivot 1 (.leaf 20) (.pivot 2 (.leaf 61) (.pivot 3 (.leaf 60) (.leaf 71))))) (.pivot 20 (.pivot 22 (.pivot 1 (.leaf 159) (.pivot 2 (.leaf 158) (.pivot 3 (.leaf 139) (.pivot 4 (.leaf 134) (.leaf 71))))) (.pivot 1 (.leaf 159) (.pivot 2 (.leaf 158) (.pivot 3 (.leaf 141) (.pivot 4 (.leaf 136) (.leaf 71)))))) (.pivot 22 (.pivot 1 (.leaf 163) (.pivot 2 (.leaf 162) (.pivot 3 (.leaf 139) (.pivot 4 (.leaf 134) (.leaf 71))))) (.leaf 131))))) (.leaf 48))) (.leaf 30)) (.leaf 1)) (.leaf 8)) [6, 18, 17, 0] [10, 7, 8, 12, 5, 11] (by decide +kernel)
theorem forces_013182 : ColourForcesClause fixedClauses [6, 18, 17, 0] [7, 8, 12, 5, 11] := by
  exact colour_tree_join 10 forces_013183 forces_013234

#print axioms forces_012566
#print axioms forces_012974
#print axioms forces_013027
#print axioms forces_012973
#print axioms forces_013109
#print axioms forces_013183
#print axioms forces_013234
#print axioms forces_013182
end FiniteTopology.R865TenTargetReplay.SplitMixed037_093
