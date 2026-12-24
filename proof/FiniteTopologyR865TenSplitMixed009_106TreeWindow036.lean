module

public import FiniteTopologyR865TenSplitMixed009_106TreeData
public import FiniteTopologyR865TenSplitMixed009_106TreeWindow035
public import FiniteTopologyR865TenSplitMixed009_106TreeWindow032
public import FiniteTopologyR865TenSplitMixed009_106TreeWindow029

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_106
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_008947 : ColourForcesClause fixedClauses [1] [4, 0, 2, 3] := by
  exact colour_tree_join 14 forces_008948 forces_009071
theorem forces_008311 : ColourForcesClause fixedClauses [1] [0, 2, 3] := by
  exact colour_tree_join 4 forces_008312 forces_008947
theorem forces_007609 : ColourForcesClause fixedClauses [1] [2, 3] := by
  exact colour_tree_join 0 forces_007610 forces_008311
theorem forces_006177 : ColourForcesClause fixedClauses [1] [3] := by
  exact colour_tree_join 2 forces_006178 forces_007609
theorem forces_009177 : ColourForcesClause fixedClauses [14, 5, 4, 0, 2] [1, 3] := by
  exact ColourTree.check_sound (.pivot 12 (.leaf 63) (.pivot 8 (.leaf 45) (.pivot 11 (.pivot 21 (.leaf 55) (.pivot 17 (.leaf 69) (.pivot 22 (.leaf 163) (.pivot 7 (.pivot 16 (.leaf 83) (.leaf 127)) (.leaf 125))))) (.pivot 9 (.pivot 17 (.leaf 69) (.pivot 18 (.pivot 21 (.leaf 55) (.pivot 22 (.pivot 6 (.leaf 6) (.pivot 10 (.leaf 18) (.pivot 13 (.pivot 15 (.leaf 10) (.pivot 19 (.leaf 68) (.leaf 19))) (.leaf 103)))) (.leaf 123))) (.leaf 205))) (.leaf 204))))) [14, 5, 4, 0, 2] [1, 3] (by decide +kernel)
theorem forces_009214 : ColourForcesClause fixedClauses [5, 4, 0, 2] [14, 1, 3] := by
  exact ColourTree.check_sound (.pivot 8 (.leaf 45) (.pivot 11 (.pivot 12 (.leaf 62) (.pivot 21 (.leaf 80) (.pivot 7 (.pivot 17 (.leaf 77) (.pivot 20 (.pivot 16 (.pivot 15 (.leaf 273) (.pivot 19 (.leaf 73) (.pivot 6 (.leaf 6) (.pivot 10 (.leaf 18) (.leaf 19))))) (.pivot 19 (.leaf 73) (.pivot 22 (.pivot 13 (.pivot 15 (.leaf 273) (.pivot 6 (.leaf 6) (.pivot 10 (.leaf 18) (.leaf 19)))) (.leaf 153)) (.leaf 127)))) (.pivot 9 (.pivot 18 (.pivot 13 (.pivot 15 (.leaf 273) (.pivot 19 (.leaf 73) (.pivot 22 (.pivot 6 (.leaf 6) (.pivot 10 (.leaf 18) (.leaf 19))) (.leaf 124)))) (.leaf 104)) (.leaf 267)) (.leaf 343)))) (.pivot 22 (.pivot 9 (.pivot 17 (.leaf 186) (.pivot 18 (.pivot 13 (.pivot 19 (.leaf 73) (.pivot 6 (.leaf 6) (.pivot 10 (.leaf 18) (.pivot 15 (.leaf 322) (.leaf 19))))) (.leaf 143)) (.leaf 140))) (.leaf 139)) (.leaf 125))))) (.pivot 9 (.pivot 12 (.leaf 63) (.pivot 18 (.pivot 13 (.pivot 21 (.leaf 355) (.pivot 17 (.leaf 186) (.pivot 22 (.pivot 15 (.leaf 322) (.pivot 6 (.leaf 6) (.pivot 10 (.leaf 18) (.pivot 19 (.leaf 191) (.leaf 19))))) (.leaf 123)))) (.leaf 103)) (.leaf 205))) (.leaf 208)))) [5, 4, 0, 2] [14, 1, 3] (by decide +kernel)
theorem forces_009176 : ColourForcesClause fixedClauses [5, 4, 0, 2] [1, 3] := by
  exact colour_tree_join 14 forces_009177 forces_009214
theorem forces_009309 : ColourForcesClause fixedClauses [12, 14, 4, 0, 2] [5, 1, 3] := by
  exact ColourTree.check_sound (.pivot 10 (.leaf 33) (.pivot 19 (.leaf 40) (.pivot 6 (.leaf 53) (.pivot 20 (.leaf 86) (.pivot 9 (.pivot 18 (.pivot 15 (.leaf 10) (.pivot 22 (.leaf 327) (.leaf 124))) (.leaf 148)) (.leaf 71)))))) [12, 14, 4, 0, 2] [5, 1, 3] (by decide +kernel)

#print axioms forces_008947
#print axioms forces_008311
#print axioms forces_007609
#print axioms forces_006177
#print axioms forces_009177
#print axioms forces_009214
#print axioms forces_009176
#print axioms forces_009309
end FiniteTopology.R865TenTargetReplay.SplitMixed009_106
