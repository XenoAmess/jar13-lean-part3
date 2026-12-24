module

public import FiniteTopologyR865TenSplitMixed009_106TreeData
public import FiniteTopologyR865TenSplitMixed009_106TreeWindow036

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_106
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_009326 : ColourForcesClause fixedClauses [14, 4, 0, 2] [12, 5, 1, 3] := by
  exact ColourTree.check_sound (.pivot 8 (.pivot 10 (.leaf 30) (.pivot 6 (.leaf 5) (.pivot 11 (.pivot 15 (.leaf 10) (.pivot 19 (.leaf 42) (.pivot 20 (.pivot 16 (.leaf 87) (.pivot 22 (.pivot 18 (.leaf 323) (.leaf 149)) (.leaf 126))) (.pivot 18 (.leaf 323) (.leaf 148))))) (.pivot 9 (.pivot 18 (.leaf 323) (.leaf 188)) (.leaf 70))))) (.pivot 11 (.pivot 20 (.pivot 17 (.leaf 69) (.pivot 21 (.leaf 55) (.pivot 22 (.pivot 16 (.pivot 10 (.leaf 218) (.pivot 6 (.leaf 119) (.pivot 7 (.pivot 15 (.leaf 10) (.pivot 19 (.leaf 68) (.leaf 19))) (.pivot 15 (.leaf 10) (.pivot 19 (.leaf 68) (.leaf 19)))))) (.pivot 10 (.leaf 218) (.pivot 13 (.pivot 18 (.pivot 9 (.pivot 6 (.leaf 227) (.pivot 15 (.leaf 10) (.pivot 19 (.leaf 68) (.leaf 19)))) (.leaf 25)) (.leaf 149)) (.leaf 268)))) (.pivot 7 (.pivot 16 (.pivot 6 (.leaf 119) (.pivot 10 (.leaf 218) (.pivot 15 (.leaf 10) (.pivot 19 (.leaf 68) (.leaf 19))))) (.leaf 127)) (.leaf 125))))) (.pivot 18 (.pivot 21 (.leaf 55) (.pivot 22 (.pivot 17 (.leaf 69) (.pivot 9 (.pivot 13 (.pivot 6 (.leaf 227) (.pivot 10 (.leaf 229) (.pivot 15 (.leaf 10) (.pivot 19 (.leaf 68) (.leaf 19))))) (.leaf 104)) (.leaf 343))) (.leaf 124))) (.leaf 267))) (.pivot 18 (.pivot 9 (.pivot 22 (.pivot 17 (.leaf 69) (.pivot 21 (.leaf 55) (.pivot 13 (.pivot 6 (.leaf 227) (.pivot 10 (.leaf 229) (.pivot 15 (.leaf 10) (.pivot 19 (.leaf 68) (.leaf 19))))) (.leaf 103)))) (.leaf 123)) (.leaf 204)) (.leaf 205)))) [14, 4, 0, 2] [12, 5, 1, 3] (by decide +kernel)
theorem forces_009308 : ColourForcesClause fixedClauses [14, 4, 0, 2] [5, 1, 3] := by
  exact colour_tree_join 12 forces_009309 forces_009326
theorem forces_009445 : ColourForcesClause fixedClauses [4, 0, 2] [14, 5, 1, 3] := by
  exact ColourTree.check_sound (.pivot 11 (.pivot 20 (.pivot 7 (.pivot 10 (.pivot 8 (.leaf 22) (.pivot 16 (.pivot 15 (.pivot 12 (.leaf 33) (.pivot 17 (.leaf 32) (.pivot 21 (.leaf 34) (.pivot 6 (.pivot 19 (.leaf 12) (.leaf 121)) (.leaf 117))))) (.leaf 120)) (.leaf 166))) (.pivot 15 (.pivot 16 (.pivot 19 (.pivot 8 (.leaf 42) (.pivot 12 (.leaf 40) (.pivot 21 (.leaf 41) (.leaf 122)))) (.pivot 6 (.pivot 12 (.leaf 53) (.leaf 121)) (.leaf 61))) (.pivot 12 (.leaf 59) (.pivot 8 (.leaf 67) (.leaf 166)))) (.leaf 52))) (.pivot 16 (.pivot 6 (.pivot 15 (.pivot 12 (.leaf 53) (.pivot 8 (.leaf 5) (.pivot 22 (.pivot 17 (.leaf 38) (.leaf 296)) (.leaf 125)))) (.pivot 10 (.pivot 8 (.leaf 5) (.leaf 120)) (.leaf 52))) (.pivot 15 (.pivot 19 (.pivot 17 (.leaf 37) (.leaf 117)) (.leaf 61)) (.leaf 8))) (.leaf 89))) (.pivot 9 (.pivot 13 (.pivot 6 (.pivot 8 (.leaf 5) (.pivot 12 (.leaf 53) (.leaf 170))) (.pivot 18 (.pivot 15 (.pivot 12 (.leaf 319) (.leaf 170)) (.leaf 8)) (.leaf 294))) (.leaf 104)) (.leaf 346))) (.pivot 18 (.pivot 9 (.pivot 22 (.pivot 13 (.pivot 15 (.pivot 12 (.leaf 319) (.pivot 21 (.leaf 57) (.leaf 297))) (.pivot 6 (.pivot 10 (.pivot 8 (.leaf 5) (.leaf 120)) (.leaf 52)) (.leaf 8))) (.leaf 103)) (.leaf 123)) (.leaf 245)) (.leaf 349))) [4, 0, 2] [14, 5, 1, 3] (by decide +kernel)
theorem forces_009307 : ColourForcesClause fixedClauses [4, 0, 2] [5, 1, 3] := by
  exact colour_tree_join 14 forces_009308 forces_009445
theorem forces_009175 : ColourForcesClause fixedClauses [4, 0, 2] [1, 3] := by
  exact colour_tree_join 5 forces_009176 forces_009307
theorem forces_009552 : ColourForcesClause fixedClauses [5, 14, 0, 2] [4, 1, 3] := by
  exact ColourTree.check_sound (.pivot 8 (.pivot 19 (.leaf 31) (.pivot 15 (.leaf 67) (.pivot 10 (.leaf 30) (.pivot 6 (.leaf 5) (.pivot 11 (.pivot 16 (.leaf 83) (.pivot 20 (.pivot 22 (.leaf 163) (.leaf 126)) (.pivot 18 (.pivot 22 (.leaf 163) (.leaf 124)) (.leaf 148)))) (.pivot 18 (.pivot 9 (.pivot 16 (.leaf 165) (.pivot 22 (.pivot 13 (.pivot 20 (.leaf 169) (.pivot 7 (.leaf 295) (.leaf 12))) (.leaf 103)) (.leaf 123))) (.leaf 70)) (.leaf 147))))))) (.pivot 11 (.pivot 12 (.pivot 15 (.leaf 65) (.pivot 20 (.leaf 170) (.pivot 19 (.leaf 40) (.pivot 18 (.pivot 16 (.leaf 83) (.pivot 22 (.leaf 163) (.leaf 124))) (.leaf 148))))) (.pivot 16 (.leaf 83) (.pivot 22 (.leaf 163) (.leaf 127)))) (.pivot 9 (.pivot 18 (.pivot 12 (.pivot 15 (.leaf 66) (.pivot 6 (.leaf 53) (.pivot 13 (.pivot 10 (.leaf 33) (.pivot 19 (.leaf 40) (.pivot 16 (.leaf 164) (.pivot 22 (.pivot 20 (.leaf 170) (.pivot 7 (.leaf 295) (.leaf 12))) (.leaf 123))))) (.leaf 103)))) (.pivot 22 (.pivot 13 (.pivot 10 (.leaf 131) (.pivot 6 (.leaf 294) (.pivot 15 (.leaf 130) (.pivot 19 (.leaf 128) (.pivot 7 (.leaf 295) (.pivot 16 (.leaf 165) (.pivot 20 (.leaf 171) (.leaf 12)))))))) (.leaf 103)) (.leaf 123))) (.leaf 209)) (.leaf 208)))) [5, 14, 0, 2] [4, 1, 3] (by decide +kernel)
theorem forces_009651 : ColourForcesClause fixedClauses [14, 0, 2] [5, 4, 1, 3] := by
  exact ColourTree.check_sound (.pivot 9 (.pivot 18 (.pivot 13 (.pivot 22 (.pivot 10 (.pivot 8 (.leaf 30) (.pivot 12 (.leaf 33) (.pivot 17 (.leaf 358) (.pivot 21 (.leaf 34) (.pivot 7 (.pivot 11 (.pivot 16 (.pivot 20 (.leaf 15) (.leaf 262)) (.leaf 271)) (.leaf 184)) (.leaf 193)))))) (.pivot 15 (.pivot 12 (.leaf 319) (.pivot 8 (.leaf 67) (.pivot 21 (.leaf 57) (.pivot 20 (.pivot 17 (.leaf 38) (.pivot 7 (.pivot 11 (.pivot 16 (.leaf 15) (.leaf 271)) (.leaf 184)) (.leaf 193))) (.leaf 195))))) (.pivot 6 (.pivot 8 (.leaf 5) (.pivot 16 (.pivot 21 (.leaf 58) (.pivot 12 (.leaf 53) (.pivot 20 (.pivot 7 (.pivot 11 (.leaf 15) (.leaf 184)) (.leaf 193)) (.leaf 195)))) (.leaf 54))) (.pivot 19 (.pivot 8 (.leaf 172) (.pivot 7 (.pivot 16 (.pivot 20 (.pivot 11 (.leaf 15) (.leaf 184)) (.leaf 195)) (.leaf 54)) (.leaf 7))) (.pivot 7 (.pivot 16 (.pivot 20 (.pivot 11 (.leaf 15) (.leaf 184)) (.leaf 195)) (.leaf 54)) (.leaf 7)))))) (.pivot 12 (.pivot 10 (.leaf 33) (.leaf 91)) (.leaf 263))) (.leaf 154)) (.pivot 7 (.pivot 20 (.pivot 8 (.pivot 10 (.leaf 22) (.pivot 15 (.leaf 67) (.leaf 276))) (.leaf 270)) (.leaf 316)) (.leaf 140))) (.leaf 252)) [14, 0, 2] [5, 4, 1, 3] (by decide +kernel)
theorem forces_009551 : ColourForcesClause fixedClauses [14, 0, 2] [4, 1, 3] := by
  exact colour_tree_join 5 forces_009552 forces_009651

#print axioms forces_009326
#print axioms forces_009308
#print axioms forces_009445
#print axioms forces_009307
#print axioms forces_009175
#print axioms forces_009552
#print axioms forces_009651
#print axioms forces_009551
end FiniteTopology.R865TenTargetReplay.SplitMixed009_106
