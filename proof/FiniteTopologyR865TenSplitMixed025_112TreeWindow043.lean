module

public import FiniteTopologyR865TenSplitMixed025_112TreeData
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow042

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed025_112
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_010142 : ColourForcesClause fixedClauses [14, 0, 1, 6, 4, 5] [22, 7, 13, 10, 2, 3] := by
  exact ColourTree.check_sound (.pivot 21 (.leaf 69) (.pivot 15 (.pivot 8 (.leaf 8) (.pivot 16 (.leaf 10) (.pivot 12 (.leaf 129) (.pivot 20 (.leaf 137) (.pivot 9 (.leaf 138) (.pivot 17 (.leaf 32) (.leaf 67))))))) (.pivot 12 (.leaf 129) (.pivot 20 (.leaf 137) (.pivot 18 (.pivot 8 (.leaf 198) (.pivot 16 (.leaf 118) (.pivot 9 (.leaf 106) (.pivot 17 (.leaf 70) (.leaf 67))))) (.pivot 8 (.pivot 9 (.leaf 9) (.pivot 17 (.leaf 14) (.pivot 11 (.leaf 130) (.pivot 19 (.leaf 131) (.leaf 132))))) (.pivot 16 (.pivot 9 (.leaf 11) (.pivot 11 (.leaf 130) (.pivot 17 (.leaf 127) (.pivot 19 (.leaf 131) (.leaf 132))))) (.pivot 11 (.leaf 130) (.pivot 19 (.leaf 131) (.leaf 71)))))))))) [14, 0, 1, 6, 4, 5] [22, 7, 13, 10, 2, 3] (by decide +kernel)
theorem forces_010197 : ColourForcesClause fixedClauses [0, 1, 6, 4, 5] [14, 22, 7, 13, 10, 2, 3] := by
  exact ColourTree.check_sound (.pivot 18 (.pivot 15 (.leaf 136) (.pivot 21 (.pivot 8 (.leaf 198) (.pivot 11 (.leaf 98) (.pivot 16 (.leaf 118) (.pivot 19 (.leaf 99) (.pivot 12 (.leaf 89) (.pivot 20 (.leaf 90) (.leaf 71))))))) (.pivot 9 (.leaf 106) (.pivot 17 (.leaf 70) (.pivot 11 (.pivot 12 (.leaf 20) (.pivot 20 (.leaf 26) (.pivot 8 (.leaf 198) (.pivot 16 (.leaf 118) (.leaf 67))))) (.pivot 19 (.pivot 8 (.leaf 198) (.pivot 12 (.leaf 21) (.pivot 16 (.leaf 118) (.pivot 20 (.leaf 28) (.leaf 67))))) (.leaf 132))))))) (.pivot 15 (.pivot 21 (.pivot 8 (.leaf 8) (.pivot 12 (.leaf 89) (.pivot 16 (.leaf 10) (.pivot 20 (.leaf 90) (.leaf 56))))) (.pivot 9 (.leaf 138) (.pivot 17 (.leaf 32) (.leaf 57)))) (.pivot 21 (.pivot 11 (.leaf 98) (.pivot 19 (.leaf 99) (.leaf 128))) (.pivot 9 (.pivot 8 (.leaf 9) (.pivot 16 (.leaf 11) (.pivot 11 (.pivot 12 (.leaf 20) (.pivot 20 (.leaf 26) (.leaf 56))) (.pivot 19 (.pivot 12 (.leaf 21) (.pivot 20 (.leaf 28) (.leaf 56))) (.leaf 128))))) (.pivot 17 (.pivot 11 (.pivot 12 (.leaf 20) (.pivot 20 (.leaf 26) (.pivot 8 (.leaf 14) (.pivot 16 (.leaf 127) (.leaf 56))))) (.pivot 19 (.pivot 8 (.leaf 14) (.pivot 12 (.leaf 21) (.pivot 16 (.leaf 127) (.pivot 20 (.leaf 28) (.leaf 56))))) (.leaf 128))) (.leaf 57)))))) [0, 1, 6, 4, 5] [14, 22, 7, 13, 10, 2, 3] (by decide +kernel)
theorem forces_010141 : ColourForcesClause fixedClauses [0, 1, 6, 4, 5] [22, 7, 13, 10, 2, 3] := by
  exact colour_tree_join 14 forces_010142 forces_010197
theorem forces_010107 : ColourForcesClause fixedClauses [0, 1, 6, 4, 5] [7, 13, 10, 2, 3] := by
  exact colour_tree_join 22 forces_010108 forces_010141
theorem forces_010045 : ColourForcesClause fixedClauses [0, 1, 6, 4, 5] [13, 10, 2, 3] := by
  exact colour_tree_join 7 forces_010046 forces_010107
theorem forces_009979 : ColourForcesClause fixedClauses [0, 1, 6, 4, 5] [10, 2, 3] := by
  exact colour_tree_join 13 forces_009980 forces_010045
theorem forces_009881 : ColourForcesClause fixedClauses [0, 1, 6, 4, 5] [2, 3] := by
  exact colour_tree_join 10 forces_009882 forces_009979
theorem forces_010304 : ColourForcesClause fixedClauses [9, 13, 1, 6, 4, 5] [0, 2, 3] := by
  exact ColourTree.check_sound (.pivot 12 (.leaf 38) (.pivot 8 (.leaf 9) (.pivot 20 (.leaf 37) (.pivot 16 (.leaf 11) (.pivot 17 (.pivot 21 (.pivot 10 (.leaf 101) (.pivot 14 (.leaf 53) (.pivot 18 (.leaf 70) (.pivot 22 (.leaf 54) (.leaf 56))))) (.pivot 7 (.pivot 11 (.pivot 10 (.leaf 101) (.pivot 14 (.leaf 53) (.pivot 18 (.leaf 70) (.pivot 22 (.leaf 54) (.leaf 56))))) (.leaf 103)) (.leaf 180))) (.pivot 21 (.pivot 11 (.pivot 7 (.pivot 10 (.leaf 101) (.pivot 14 (.leaf 53) (.pivot 18 (.leaf 106) (.pivot 22 (.leaf 54) (.leaf 56))))) (.leaf 12)) (.leaf 388)) (.pivot 7 (.pivot 11 (.pivot 10 (.leaf 101) (.pivot 14 (.leaf 53) (.pivot 15 (.pivot 19 (.pivot 18 (.leaf 106) (.pivot 22 (.leaf 54) (.leaf 56))) (.leaf 179)) (.leaf 13)))) (.leaf 103)) (.leaf 12)))))))) [9, 13, 1, 6, 4, 5] [0, 2, 3] (by decide +kernel)

#print axioms forces_010142
#print axioms forces_010197
#print axioms forces_010141
#print axioms forces_010107
#print axioms forces_010045
#print axioms forces_009979
#print axioms forces_009881
#print axioms forces_010304
end FiniteTopology.R865TenTargetReplay.SplitMixed025_112
