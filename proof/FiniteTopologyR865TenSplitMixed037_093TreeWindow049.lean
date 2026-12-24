module

public import FiniteTopologyR865TenSplitMixed037_093TreeData
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow048

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed037_093
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_012751 : ColourForcesClause fixedClauses [15, 12, 18, 17, 0] [13, 6, 5, 11] := by
  exact ColourTree.check_sound (.pivot 14 (.pivot 1 (.leaf 320) (.pivot 2 (.leaf 367) (.pivot 16 (.pivot 4 (.leaf 363) (.pivot 19 (.leaf 78) (.pivot 7 (.pivot 3 (.leaf 415) (.pivot 20 (.leaf 220) (.pivot 21 (.leaf 35) (.pivot 22 (.leaf 172) (.leaf 39))))) (.leaf 1)))) (.pivot 7 (.pivot 4 (.leaf 418) (.pivot 3 (.leaf 415) (.pivot 21 (.leaf 35) (.pivot 10 (.pivot 19 (.leaf 78) (.pivot 20 (.leaf 223) (.pivot 9 (.pivot 22 (.leaf 172) (.leaf 39)) (.leaf 2)))) (.leaf 213))))) (.leaf 1))))) (.pivot 16 (.pivot 1 (.leaf 320) (.pivot 2 (.leaf 400) (.pivot 7 (.pivot 8 (.pivot 19 (.leaf 78) (.pivot 3 (.leaf 399) (.pivot 4 (.leaf 363) (.pivot 9 (.pivot 21 (.leaf 35) (.pivot 10 (.pivot 20 (.leaf 220) (.pivot 22 (.leaf 172) (.leaf 39))) (.leaf 218))) (.leaf 2))))) (.leaf 30)) (.leaf 1)))) (.pivot 7 (.pivot 1 (.leaf 320) (.pivot 2 (.leaf 333) (.pivot 8 (.pivot 9 (.pivot 10 (.pivot 4 (.leaf 416) (.pivot 3 (.leaf 415) (.pivot 19 (.leaf 78) (.pivot 20 (.leaf 421) (.pivot 21 (.leaf 35) (.pivot 22 (.leaf 172) (.leaf 39))))))) (.leaf 213)) (.leaf 2)) (.leaf 30)))) (.leaf 1)))) [15, 12, 18, 17, 0] [13, 6, 5, 11] (by decide +kernel)
theorem forces_012844 : ColourForcesClause fixedClauses [16, 8, 12, 18, 17, 0] [15, 13, 6, 5, 11] := by
  exact ColourTree.check_sound (.pivot 14 (.pivot 19 (.leaf 210) (.pivot 7 (.pivot 21 (.leaf 396) (.pivot 20 (.leaf 220) (.pivot 22 (.leaf 211) (.pivot 2 (.leaf 367) (.pivot 10 (.pivot 1 (.leaf 411) (.pivot 3 (.leaf 399) (.pivot 4 (.leaf 363) (.leaf 39)))) (.leaf 26)))))) (.leaf 1))) (.pivot 7 (.pivot 2 (.leaf 400) (.pivot 19 (.leaf 278) (.pivot 9 (.pivot 10 (.pivot 1 (.leaf 412) (.pivot 3 (.leaf 399) (.pivot 4 (.leaf 363) (.pivot 20 (.leaf 220) (.pivot 21 (.leaf 396) (.pivot 22 (.leaf 211) (.leaf 39))))))) (.leaf 26)) (.leaf 2)))) (.leaf 1))) [16, 8, 12, 18, 17, 0] [15, 13, 6, 5, 11] (by decide +kernel)
theorem forces_012889 : ColourForcesClause fixedClauses [8, 12, 18, 17, 0] [16, 15, 13, 6, 5, 11] := by
  exact ColourTree.check_sound (.pivot 14 (.pivot 7 (.pivot 19 (.leaf 210) (.pivot 21 (.leaf 419) (.pivot 10 (.pivot 20 (.leaf 223) (.pivot 9 (.pivot 22 (.leaf 216) (.pivot 1 (.leaf 411) (.pivot 2 (.leaf 367) (.pivot 3 (.leaf 417) (.pivot 4 (.leaf 418) (.leaf 39)))))) (.leaf 2))) (.leaf 26)))) (.leaf 1)) (.pivot 7 (.pivot 10 (.pivot 9 (.pivot 4 (.pivot 19 (.leaf 277) (.pivot 20 (.leaf 136) (.pivot 21 (.leaf 315) (.pivot 22 (.leaf 134) (.leaf 56))))) (.pivot 1 (.pivot 19 (.leaf 20) (.pivot 20 (.leaf 159) (.pivot 21 (.leaf 289) (.pivot 22 (.leaf 200) (.leaf 56))))) (.pivot 2 (.pivot 3 (.pivot 19 (.leaf 60) (.pivot 20 (.leaf 158) (.pivot 21 (.leaf 100) (.pivot 22 (.leaf 162) (.leaf 56))))) (.pivot 19 (.leaf 61) (.pivot 20 (.leaf 158) (.pivot 21 (.leaf 341) (.pivot 22 (.leaf 162) (.leaf 56)))))) (.pivot 3 (.pivot 19 (.leaf 60) (.pivot 20 (.leaf 199) (.pivot 21 (.leaf 100) (.pivot 22 (.leaf 201) (.leaf 56))))) (.leaf 53))))) (.leaf 2)) (.leaf 26)) (.leaf 1))) [8, 12, 18, 17, 0] [16, 15, 13, 6, 5, 11] (by decide +kernel)
theorem forces_012843 : ColourForcesClause fixedClauses [8, 12, 18, 17, 0] [15, 13, 6, 5, 11] := by
  exact colour_tree_join 16 forces_012844 forces_012889
theorem forces_012970 : ColourForcesClause fixedClauses [12, 18, 17, 0] [8, 15, 13, 6, 5, 11] := by
  exact ColourTree.check_sound (.leaf 65) [12, 18, 17, 0] [8, 15, 13, 6, 5, 11] (by decide +kernel)
theorem forces_012842 : ColourForcesClause fixedClauses [12, 18, 17, 0] [15, 13, 6, 5, 11] := by
  exact colour_tree_join 8 forces_012843 forces_012970
theorem forces_012750 : ColourForcesClause fixedClauses [12, 18, 17, 0] [13, 6, 5, 11] := by
  exact colour_tree_join 15 forces_012751 forces_012842
theorem forces_012614 : ColourForcesClause fixedClauses [12, 18, 17, 0] [6, 5, 11] := by
  exact colour_tree_join 13 forces_012615 forces_012750

#print axioms forces_012751
#print axioms forces_012844
#print axioms forces_012889
#print axioms forces_012843
#print axioms forces_012970
#print axioms forces_012842
#print axioms forces_012750
#print axioms forces_012614
end FiniteTopology.R865TenTargetReplay.SplitMixed037_093
