module

public import FiniteTopologyR865TenSplitMixed009_106TreeData
public import FiniteTopologyR865TenSplitMixed009_106TreeWindow037

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_106
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_009747 : ColourForcesClause fixedClauses [5, 0, 2] [14, 4, 1, 3] := by
  exact ColourTree.check_sound (.pivot 18 (.pivot 9 (.pivot 13 (.pivot 15 (.pivot 12 (.leaf 319) (.pivot 22 (.pivot 17 (.leaf 38) (.pivot 8 (.leaf 67) (.pivot 21 (.leaf 57) (.pivot 7 (.pivot 11 (.pivot 16 (.pivot 20 (.leaf 15) (.leaf 114)) (.leaf 155)) (.leaf 203)) (.leaf 197))))) (.leaf 88))) (.pivot 22 (.pivot 10 (.pivot 17 (.leaf 358) (.pivot 8 (.leaf 30) (.pivot 21 (.leaf 34) (.pivot 12 (.leaf 33) (.pivot 7 (.pivot 11 (.pivot 16 (.pivot 20 (.leaf 15) (.leaf 114)) (.leaf 43)) (.leaf 199)) (.leaf 9)))))) (.pivot 6 (.pivot 16 (.pivot 21 (.leaf 58) (.pivot 11 (.pivot 8 (.leaf 5) (.pivot 7 (.pivot 20 (.leaf 15) (.leaf 114)) (.leaf 9))) (.leaf 189))) (.leaf 43)) (.pivot 19 (.pivot 11 (.pivot 16 (.pivot 8 (.leaf 42) (.pivot 7 (.pivot 20 (.leaf 15) (.leaf 114)) (.leaf 9))) (.leaf 43)) (.leaf 189)) (.pivot 7 (.pivot 11 (.pivot 16 (.pivot 20 (.leaf 15) (.leaf 114)) (.leaf 43)) (.leaf 189)) (.leaf 9))))) (.leaf 88))) (.pivot 15 (.pivot 20 (.pivot 21 (.leaf 57) (.leaf 232)) (.leaf 104)) (.pivot 7 (.pivot 10 (.pivot 16 (.pivot 20 (.pivot 8 (.leaf 22) (.pivot 21 (.leaf 34) (.leaf 232))) (.leaf 104)) (.leaf 43)) (.leaf 230)) (.leaf 9)))) (.pivot 11 (.pivot 16 (.pivot 7 (.pivot 20 (.pivot 15 (.pivot 17 (.leaf 38) (.leaf 201)) (.leaf 72)) (.leaf 114)) (.leaf 139)) (.leaf 25)) (.leaf 245))) (.leaf 222)) [5, 0, 2] [14, 4, 1, 3] (by decide +kernel)
theorem forces_009858 : ColourForcesClause fixedClauses [0, 2] [5, 14, 4, 1, 3] := by
  exact ColourTree.check_sound (.pivot 18 (.pivot 9 (.pivot 13 (.pivot 22 (.pivot 15 (.pivot 12 (.leaf 319) (.pivot 17 (.leaf 38) (.pivot 7 (.pivot 8 (.leaf 67) (.pivot 21 (.leaf 57) (.pivot 11 (.pivot 20 (.pivot 16 (.leaf 15) (.leaf 155)) (.leaf 114)) (.leaf 184)))) (.leaf 193)))) (.pivot 10 (.pivot 7 (.pivot 8 (.leaf 22) (.leaf 120)) (.leaf 9)) (.leaf 52))) (.leaf 88)) (.leaf 154)) (.leaf 252)) (.leaf 222)) [0, 2] [5, 14, 4, 1, 3] (by decide +kernel)
theorem forces_009746 : ColourForcesClause fixedClauses [0, 2] [14, 4, 1, 3] := by
  exact colour_tree_join 5 forces_009747 forces_009858
theorem forces_009550 : ColourForcesClause fixedClauses [0, 2] [4, 1, 3] := by
  exact colour_tree_join 14 forces_009551 forces_009746
theorem forces_009174 : ColourForcesClause fixedClauses [0, 2] [1, 3] := by
  exact colour_tree_join 4 forces_009175 forces_009550
theorem forces_009895 : ColourForcesClause fixedClauses [14, 5, 11, 4, 2] [0, 1, 3] := by
  exact ColourTree.check_sound (.pivot 16 (.leaf 83) (.pivot 20 (.pivot 12 (.leaf 62) (.pivot 8 (.leaf 45) (.pivot 10 (.pivot 22 (.leaf 131) (.leaf 127)) (.leaf 360)))) (.pivot 18 (.pivot 6 (.leaf 294) (.leaf 16)) (.leaf 149)))) [14, 5, 11, 4, 2] [0, 1, 3] (by decide +kernel)
theorem forces_009914 : ColourForcesClause fixedClauses [7, 20, 5, 11, 4, 2] [14, 0, 1, 3] := by
  exact ColourTree.check_sound (.pivot 16 (.pivot 21 (.leaf 80) (.pivot 8 (.leaf 44) (.pivot 10 (.pivot 6 (.pivot 17 (.leaf 77) (.pivot 12 (.leaf 62) (.pivot 15 (.pivot 19 (.leaf 12) (.pivot 9 (.pivot 13 (.pivot 18 (.pivot 22 (.leaf 15) (.leaf 28)) (.leaf 248)) (.leaf 98)) (.leaf 274))) (.pivot 19 (.pivot 9 (.pivot 13 (.pivot 18 (.pivot 22 (.leaf 15) (.leaf 258)) (.leaf 241)) (.leaf 361)) (.leaf 14)) (.pivot 9 (.pivot 13 (.pivot 18 (.pivot 22 (.leaf 15) (.leaf 28)) (.leaf 241)) (.leaf 98)) (.leaf 14)))))) (.pivot 12 (.leaf 62) (.pivot 13 (.pivot 9 (.pivot 17 (.leaf 77) (.pivot 18 (.pivot 22 (.leaf 15) (.leaf 359)) (.leaf 95))) (.leaf 3)) (.leaf 101)))) (.pivot 9 (.pivot 18 (.pivot 17 (.leaf 77) (.pivot 13 (.pivot 22 (.leaf 15) (.leaf 27)) (.leaf 96))) (.leaf 212)) (.leaf 210))))) (.pivot 8 (.leaf 44) (.pivot 12 (.leaf 62) (.pivot 10 (.pivot 19 (.pivot 6 (.pivot 21 (.leaf 80) (.pivot 15 (.pivot 17 (.leaf 77) (.pivot 22 (.pivot 9 (.pivot 13 (.pivot 18 (.leaf 21) (.leaf 149)) (.leaf 268)) (.leaf 25)) (.leaf 127))) (.leaf 17))) (.leaf 16)) (.leaf 269)) (.leaf 360))))) [7, 20, 5, 11, 4, 2] [14, 0, 1, 3] (by decide +kernel)
theorem forces_010005 : ColourForcesClause fixedClauses [20, 5, 11, 4, 2] [7, 14, 0, 1, 3] := by
  exact ColourTree.check_sound (.pivot 16 (.pivot 9 (.pivot 12 (.leaf 62) (.pivot 8 (.leaf 45) (.pivot 22 (.pivot 10 (.pivot 13 (.pivot 21 (.leaf 80) (.pivot 18 (.pivot 17 (.leaf 78) (.pivot 6 (.pivot 15 (.pivot 19 (.leaf 21) (.leaf 272)) (.leaf 256)) (.leaf 0))) (.leaf 140))) (.leaf 143)) (.leaf 219)) (.leaf 125)))) (.leaf 139)) (.pivot 9 (.pivot 22 (.pivot 13 (.pivot 18 (.pivot 12 (.leaf 62) (.pivot 8 (.leaf 45) (.pivot 10 (.pivot 19 (.pivot 6 (.pivot 15 (.leaf 21) (.leaf 17)) (.leaf 0)) (.leaf 269)) (.leaf 219)))) (.leaf 140)) (.leaf 143)) (.leaf 265)) (.leaf 25))) [20, 5, 11, 4, 2] [7, 14, 0, 1, 3] (by decide +kernel)

#print axioms forces_009747
#print axioms forces_009858
#print axioms forces_009746
#print axioms forces_009550
#print axioms forces_009174
#print axioms forces_009895
#print axioms forces_009914
#print axioms forces_010005
end FiniteTopology.R865TenTargetReplay.SplitMixed009_106
