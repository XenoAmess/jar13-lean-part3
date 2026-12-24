module

public import FiniteTopologyR865TenSplitMixed028_056TreeData
public import FiniteTopologyR865TenSplitMixed028_056TreeWindow031
public import FiniteTopologyR865TenSplitMixed028_056TreeWindow030

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed028_056
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_009364 : ColourForcesClause fixedClauses [1, 6] [0, 3, 4, 5] := by
  exact colour_tree_join 2 forces_009365 forces_009540
theorem forces_009691 : ColourForcesClause fixedClauses [6] [1, 0, 3, 4, 5] := by
  exact ColourTree.check_sound (.leaf 73) [6] [1, 0, 3, 4, 5] (by decide +kernel)
theorem forces_009363 : ColourForcesClause fixedClauses [6] [0, 3, 4, 5] := by
  exact colour_tree_join 1 forces_009364 forces_009691
theorem forces_008887 : ColourForcesClause fixedClauses [6] [3, 4, 5] := by
  exact colour_tree_join 0 forces_008888 forces_009363
theorem forces_009693 : ColourForcesClause fixedClauses [7] [6, 3, 4, 5] := by
  exact ColourTree.check_sound (.pivot 14 (.pivot 0 (.pivot 2 (.pivot 15 (.leaf 50) (.pivot 11 (.leaf 29) (.pivot 12 (.pivot 18 (.leaf 53) (.pivot 16 (.leaf 192) (.leaf 5))) (.leaf 20)))) (.pivot 1 (.pivot 12 (.pivot 15 (.leaf 167) (.pivot 16 (.leaf 192) (.leaf 5))) (.pivot 11 (.pivot 9 (.leaf 238) (.pivot 16 (.leaf 154) (.pivot 8 (.pivot 19 (.leaf 127) (.pivot 15 (.leaf 47) (.leaf 3))) (.leaf 1)))) (.leaf 20))) (.leaf 14))) (.pivot 1 (.pivot 2 (.pivot 9 (.leaf 124) (.pivot 12 (.leaf 89) (.pivot 11 (.pivot 8 (.pivot 16 (.leaf 56) (.pivot 19 (.leaf 83) (.pivot 15 (.leaf 47) (.leaf 3)))) (.leaf 1)) (.leaf 20)))) (.leaf 35)) (.leaf 73))) (.pivot 2 (.pivot 1 (.pivot 18 (.pivot 19 (.pivot 8 (.leaf 252) (.pivot 16 (.pivot 0 (.leaf 168) (.pivot 9 (.leaf 124) (.leaf 1))) (.leaf 2))) (.leaf 137)) (.leaf 136)) (.pivot 0 (.pivot 18 (.pivot 15 (.pivot 11 (.leaf 29) (.pivot 10 (.leaf 119) (.leaf 102))) (.leaf 170)) (.leaf 136)) (.leaf 73))) (.pivot 0 (.pivot 1 (.pivot 18 (.pivot 15 (.pivot 19 (.leaf 168) (.leaf 137)) (.leaf 170)) (.leaf 136)) (.leaf 14)) (.leaf 35)))) [7] [6, 3, 4, 5] (by decide +kernel)
theorem forces_009784 : ColourForcesClause fixedClauses [] [7, 6, 3, 4, 5] := by
  exact ColourTree.check_sound (.pivot 14 (.pivot 2 (.pivot 11 (.pivot 0 (.pivot 12 (.pivot 1 (.leaf 7) (.pivot 8 (.pivot 15 (.leaf 50) (.pivot 10 (.pivot 9 (.pivot 16 (.leaf 135) (.leaf 5)) (.leaf 3)) (.leaf 6))) (.leaf 30))) (.leaf 138)) (.pivot 1 (.pivot 9 (.pivot 12 (.pivot 16 (.leaf 78) (.pivot 10 (.pivot 17 (.leaf 111) (.leaf 17)) (.leaf 81))) (.leaf 138)) (.leaf 131)) (.leaf 73))) (.leaf 134)) (.pivot 0 (.pivot 1 (.pivot 11 (.pivot 9 (.leaf 238) (.leaf 131)) (.leaf 134)) (.leaf 14)) (.leaf 35))) (.pivot 0 (.pivot 11 (.pivot 8 (.pivot 18 (.pivot 15 (.pivot 1 (.pivot 9 (.leaf 0) (.leaf 131)) (.pivot 2 (.pivot 16 (.pivot 9 (.pivot 12 (.pivot 19 (.leaf 62) (.leaf 137)) (.leaf 138)) (.leaf 131)) (.leaf 126)) (.leaf 14))) (.leaf 170)) (.leaf 136)) (.leaf 30)) (.leaf 134)) (.pivot 1 (.pivot 2 (.pivot 11 (.pivot 8 (.pivot 18 (.pivot 15 (.pivot 16 (.pivot 9 (.pivot 12 (.pivot 19 (.leaf 62) (.leaf 137)) (.leaf 138)) (.leaf 131)) (.leaf 126)) (.leaf 170)) (.leaf 136)) (.leaf 30)) (.leaf 134)) (.leaf 35)) (.leaf 73)))) [] [7, 6, 3, 4, 5] (by decide +kernel)
theorem forces_009692 : ColourForcesClause fixedClauses [] [6, 3, 4, 5] := by
  exact colour_tree_join 7 forces_009693 forces_009784
theorem forces_008886 : ColourForcesClause fixedClauses [] [3, 4, 5] := by
  exact colour_tree_join 6 forces_008887 forces_009692

#print axioms forces_009364
#print axioms forces_009691
#print axioms forces_009363
#print axioms forces_008887
#print axioms forces_009693
#print axioms forces_009784
#print axioms forces_009692
#print axioms forces_008886
end FiniteTopology.R865TenTargetReplay.SplitMixed028_056
