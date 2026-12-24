module

public import FiniteTopologyR865TenSplitMixed009_106TreeData
public import FiniteTopologyR865TenSplitMixed009_106TreeWindow040
public import FiniteTopologyR865TenSplitMixed009_106TreeWindow038

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_106
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_010459 : ColourForcesClause fixedClauses [2] [4, 0, 1, 3] := by
  exact colour_tree_join 14 forces_010460 forces_010555
theorem forces_009891 : ColourForcesClause fixedClauses [2] [0, 1, 3] := by
  exact colour_tree_join 4 forces_009892 forces_010459
theorem forces_009173 : ColourForcesClause fixedClauses [2] [1, 3] := by
  exact colour_tree_join 0 forces_009174 forces_009891
theorem forces_010643 : ColourForcesClause fixedClauses [14, 5, 11, 4, 0] [2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 16 (.leaf 83) (.pivot 20 (.pivot 22 (.leaf 163) (.leaf 265)) (.pivot 18 (.pivot 22 (.leaf 163) (.leaf 124)) (.leaf 149)))) [14, 5, 11, 4, 0] [2, 1, 3] (by decide +kernel)
theorem forces_010656 : ColourForcesClause fixedClauses [7, 20, 5, 11, 4, 0] [14, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 16 (.pivot 15 (.leaf 273) (.pivot 19 (.leaf 73) (.pivot 18 (.pivot 13 (.pivot 9 (.pivot 22 (.leaf 15) (.pivot 6 (.leaf 6) (.pivot 10 (.leaf 18) (.pivot 8 (.pivot 12 (.pivot 17 (.pivot 21 (.leaf 13) (.leaf 79)) (.leaf 85)) (.leaf 84)) (.leaf 291))))) (.pivot 6 (.leaf 6) (.pivot 10 (.leaf 18) (.pivot 12 (.pivot 8 (.pivot 17 (.pivot 21 (.leaf 13) (.leaf 293)) (.leaf 236)) (.leaf 2)) (.leaf 223))))) (.pivot 12 (.pivot 17 (.pivot 8 (.pivot 21 (.leaf 13) (.leaf 110)) (.leaf 158)) (.leaf 198)) (.leaf 142))) (.pivot 21 (.pivot 17 (.pivot 8 (.pivot 12 (.leaf 13) (.pivot 6 (.leaf 6) (.pivot 10 (.leaf 18) (.leaf 318)))) (.leaf 215)) (.leaf 150)) (.leaf 285))))) (.pivot 8 (.pivot 21 (.pivot 17 (.pivot 15 (.leaf 273) (.pivot 19 (.leaf 73) (.pivot 22 (.pivot 9 (.pivot 13 (.pivot 18 (.pivot 6 (.leaf 6) (.pivot 10 (.leaf 18) (.pivot 12 (.leaf 20) (.leaf 315)))) (.leaf 149)) (.leaf 153)) (.leaf 25)) (.leaf 126)))) (.leaf 23)) (.leaf 182)) (.leaf 157))) [7, 20, 5, 11, 4, 0] [14, 2, 1, 3] (by decide +kernel)
theorem forces_010739 : ColourForcesClause fixedClauses [20, 5, 11, 4, 0] [7, 14, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 12 (.pivot 16 (.pivot 8 (.pivot 21 (.pivot 17 (.pivot 19 (.leaf 73) (.pivot 15 (.leaf 281) (.pivot 9 (.pivot 13 (.pivot 18 (.pivot 22 (.leaf 20) (.leaf 278)) (.leaf 140)) (.leaf 143)) (.leaf 139)))) (.leaf 134)) (.pivot 13 (.pivot 15 (.leaf 281) (.leaf 146)) (.leaf 110))) (.leaf 1)) (.pivot 21 (.pivot 8 (.pivot 17 (.pivot 19 (.leaf 73) (.pivot 9 (.pivot 15 (.leaf 281) (.pivot 22 (.pivot 13 (.pivot 18 (.leaf 20) (.leaf 140)) (.leaf 143)) (.leaf 126))) (.leaf 25))) (.leaf 23)) (.leaf 1)) (.leaf 182))) (.leaf 145)) [20, 5, 11, 4, 0] [7, 14, 2, 1, 3] (by decide +kernel)
theorem forces_010655 : ColourForcesClause fixedClauses [20, 5, 11, 4, 0] [14, 2, 1, 3] := by
  exact colour_tree_join 7 forces_010656 forces_010739
theorem forces_010784 : ColourForcesClause fixedClauses [5, 11, 4, 0] [20, 14, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 18 (.pivot 9 (.pivot 22 (.pivot 13 (.pivot 17 (.pivot 12 (.pivot 19 (.leaf 73) (.pivot 8 (.pivot 15 (.leaf 281) (.pivot 21 (.leaf 20) (.leaf 49))) (.pivot 7 (.pivot 15 (.leaf 273) (.pivot 6 (.leaf 6) (.pivot 10 (.leaf 18) (.leaf 292)))) (.leaf 1)))) (.leaf 48)) (.leaf 299)) (.leaf 104)) (.leaf 124)) (.pivot 17 (.pivot 12 (.pivot 8 (.pivot 21 (.pivot 19 (.leaf 73) (.pivot 10 (.leaf 18) (.leaf 337))) (.leaf 49)) (.leaf 2)) (.leaf 48)) (.leaf 236))) (.leaf 316)) [5, 11, 4, 0] [20, 14, 2, 1, 3] (by decide +kernel)

#print axioms forces_010459
#print axioms forces_009891
#print axioms forces_009173
#print axioms forces_010643
#print axioms forces_010656
#print axioms forces_010739
#print axioms forces_010655
#print axioms forces_010784
end FiniteTopology.R865TenTargetReplay.SplitMixed009_106
