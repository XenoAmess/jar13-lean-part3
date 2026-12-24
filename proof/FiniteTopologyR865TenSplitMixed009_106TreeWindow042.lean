module

public import FiniteTopologyR865TenSplitMixed009_106TreeData
public import FiniteTopologyR865TenSplitMixed009_106TreeWindow041

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_106
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_010654 : ColourForcesClause fixedClauses [5, 11, 4, 0] [14, 2, 1, 3] := by
  exact colour_tree_join 20 forces_010655 forces_010784
theorem forces_010642 : ColourForcesClause fixedClauses [5, 11, 4, 0] [2, 1, 3] := by
  exact colour_tree_join 14 forces_010643 forces_010654
theorem forces_010828 : ColourForcesClause fixedClauses [7, 20, 14, 11, 4, 0] [5, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 16 (.pivot 10 (.leaf 218) (.pivot 6 (.leaf 119) (.pivot 9 (.pivot 18 (.pivot 22 (.pivot 13 (.leaf 15) (.pivot 15 (.leaf 10) (.pivot 19 (.leaf 68) (.pivot 8 (.pivot 12 (.pivot 17 (.pivot 21 (.leaf 13) (.leaf 110)) (.leaf 198)) (.leaf 142)) (.leaf 158))))) (.pivot 8 (.pivot 12 (.pivot 21 (.pivot 17 (.leaf 13) (.leaf 85)) (.leaf 79)) (.leaf 84)) (.leaf 291))) (.pivot 21 (.pivot 8 (.pivot 12 (.pivot 17 (.leaf 13) (.leaf 150)) (.leaf 318)) (.leaf 215)) (.leaf 167))) (.pivot 12 (.pivot 21 (.pivot 8 (.pivot 17 (.leaf 13) (.leaf 236)) (.leaf 2)) (.leaf 293)) (.leaf 223))))) (.pivot 22 (.pivot 18 (.pivot 10 (.leaf 218) (.pivot 9 (.pivot 13 (.pivot 6 (.leaf 227) (.pivot 8 (.pivot 12 (.pivot 17 (.pivot 21 (.leaf 20) (.leaf 182)) (.leaf 23)) (.leaf 315)) (.leaf 157))) (.pivot 8 (.pivot 19 (.leaf 68) (.leaf 153)) (.leaf 157))) (.leaf 25))) (.leaf 149)) (.leaf 265))) [7, 20, 14, 11, 4, 0] [5, 2, 1, 3] (by decide +kernel)
theorem forces_010903 : ColourForcesClause fixedClauses [20, 14, 11, 4, 0] [7, 5, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 12 (.pivot 16 (.pivot 21 (.pivot 17 (.pivot 10 (.leaf 214) (.pivot 8 (.pivot 6 (.leaf 118) (.pivot 15 (.leaf 10) (.pivot 9 (.pivot 13 (.pivot 18 (.pivot 22 (.leaf 20) (.leaf 278)) (.leaf 140)) (.leaf 143)) (.leaf 139)))) (.leaf 1))) (.leaf 134)) (.pivot 13 (.pivot 18 (.pivot 22 (.pivot 6 (.leaf 119) (.pivot 10 (.leaf 218) (.pivot 9 (.pivot 15 (.leaf 10) (.leaf 146)) (.leaf 139)))) (.leaf 79)) (.leaf 140)) (.leaf 110))) (.pivot 21 (.pivot 17 (.pivot 8 (.pivot 10 (.leaf 214) (.pivot 18 (.pivot 9 (.pivot 22 (.pivot 13 (.leaf 20) (.leaf 143)) (.leaf 265)) (.leaf 25)) (.leaf 140))) (.leaf 1)) (.leaf 23)) (.leaf 182))) (.leaf 145)) [20, 14, 11, 4, 0] [7, 5, 2, 1, 3] (by decide +kernel)
theorem forces_010827 : ColourForcesClause fixedClauses [20, 14, 11, 4, 0] [5, 2, 1, 3] := by
  exact colour_tree_join 7 forces_010828 forces_010903
theorem forces_010958 : ColourForcesClause fixedClauses [14, 11, 4, 0] [20, 5, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 18 (.pivot 17 (.pivot 12 (.pivot 21 (.pivot 10 (.leaf 214) (.pivot 6 (.leaf 118) (.pivot 8 (.pivot 9 (.pivot 22 (.pivot 13 (.leaf 20) (.leaf 104)) (.leaf 124)) (.leaf 71)) (.leaf 292)))) (.leaf 49)) (.leaf 48)) (.leaf 299)) (.leaf 316)) [14, 11, 4, 0] [20, 5, 2, 1, 3] (by decide +kernel)
theorem forces_010826 : ColourForcesClause fixedClauses [14, 11, 4, 0] [5, 2, 1, 3] := by
  exact colour_tree_join 20 forces_010827 forces_010958
theorem forces_010983 : ColourForcesClause fixedClauses [6, 16, 7, 20, 11, 4, 0] [14, 5, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 13 (.pivot 22 (.pivot 9 (.pivot 18 (.leaf 15) (.pivot 15 (.pivot 10 (.pivot 19 (.leaf 12) (.pivot 8 (.pivot 12 (.pivot 17 (.pivot 21 (.leaf 13) (.leaf 306)) (.leaf 150)) (.leaf 121)) (.leaf 215))) (.pivot 12 (.pivot 21 (.pivot 8 (.pivot 17 (.leaf 13) (.leaf 150)) (.leaf 215)) (.leaf 122)) (.leaf 317))) (.pivot 8 (.pivot 12 (.pivot 21 (.pivot 17 (.leaf 13) (.leaf 150)) (.leaf 285)) (.leaf 312)) (.leaf 120)))) (.pivot 15 (.pivot 10 (.pivot 19 (.leaf 12) (.pivot 8 (.pivot 17 (.pivot 21 (.pivot 12 (.leaf 13) (.leaf 121)) (.leaf 307)) (.leaf 236)) (.leaf 2))) (.pivot 12 (.pivot 21 (.pivot 8 (.pivot 17 (.leaf 13) (.leaf 236)) (.leaf 2)) (.leaf 122)) (.leaf 223))) (.leaf 130))) (.pivot 10 (.pivot 8 (.pivot 17 (.pivot 12 (.pivot 21 (.leaf 13) (.leaf 79)) (.leaf 84)) (.leaf 85)) (.pivot 15 (.pivot 19 (.leaf 12) (.leaf 308)) (.leaf 120))) (.leaf 131))) (.pivot 17 (.pivot 8 (.pivot 12 (.pivot 21 (.leaf 13) (.leaf 110)) (.leaf 142)) (.leaf 158)) (.pivot 10 (.pivot 15 (.pivot 19 (.leaf 12) (.leaf 128)) (.leaf 160)) (.leaf 309)))) [6, 16, 7, 20, 11, 4, 0] [14, 5, 2, 1, 3] (by decide +kernel)

#print axioms forces_010654
#print axioms forces_010642
#print axioms forces_010828
#print axioms forces_010903
#print axioms forces_010827
#print axioms forces_010958
#print axioms forces_010826
#print axioms forces_010983
end FiniteTopology.R865TenTargetReplay.SplitMixed009_106
