module

public import FiniteTopologyR865TenSplitMixed009_106TreeData
public import FiniteTopologyR865TenSplitMixed009_106TreeWindow039

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_106
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_010347 : ColourForcesClause fixedClauses [11, 4, 2] [20, 14, 5, 0, 1, 3] := by
  exact ColourTree.check_sound (.pivot 6 (.pivot 10 (.pivot 19 (.pivot 15 (.pivot 9 (.pivot 13 (.pivot 18 (.pivot 22 (.leaf 21) (.leaf 124)) (.leaf 316)) (.leaf 104)) (.leaf 346)) (.leaf 283)) (.leaf 46)) (.leaf 94)) (.leaf 116)) [11, 4, 2] [20, 14, 5, 0, 1, 3] (by decide +kernel)
theorem forces_010229 : ColourForcesClause fixedClauses [11, 4, 2] [14, 5, 0, 1, 3] := by
  exact colour_tree_join 20 forces_010230 forces_010347
theorem forces_010091 : ColourForcesClause fixedClauses [11, 4, 2] [5, 0, 1, 3] := by
  exact colour_tree_join 14 forces_010092 forces_010229
theorem forces_009893 : ColourForcesClause fixedClauses [11, 4, 2] [0, 1, 3] := by
  exact colour_tree_join 5 forces_009894 forces_010091
theorem forces_010364 : ColourForcesClause fixedClauses [4, 2] [11, 0, 1, 3] := by
  exact ColourTree.check_sound (.pivot 9 (.pivot 18 (.pivot 14 (.pivot 5 (.pivot 13 (.pivot 15 (.leaf 130) (.pivot 22 (.pivot 12 (.leaf 63) (.pivot 8 (.leaf 45) (.pivot 21 (.leaf 55) (.leaf 289)))) (.leaf 123))) (.leaf 103)) (.pivot 22 (.pivot 13 (.pivot 12 (.leaf 327) (.pivot 8 (.leaf 323) (.pivot 6 (.pivot 10 (.pivot 19 (.pivot 15 (.leaf 21) (.pivot 21 (.leaf 55) (.leaf 289))) (.leaf 97)) (.leaf 93)) (.leaf 99)))) (.leaf 103)) (.leaf 123))) (.pivot 5 (.pivot 22 (.pivot 13 (.pivot 21 (.leaf 355) (.pivot 15 (.pivot 6 (.pivot 10 (.pivot 19 (.leaf 21) (.leaf 97)) (.leaf 93)) (.leaf 106)) (.leaf 289))) (.leaf 103)) (.leaf 123)) (.pivot 22 (.pivot 13 (.pivot 15 (.pivot 6 (.pivot 10 (.pivot 19 (.leaf 21) (.leaf 97)) (.leaf 93)) (.leaf 106)) (.leaf 290)) (.leaf 103)) (.leaf 123)))) (.pivot 5 (.pivot 6 (.pivot 14 (.pivot 15 (.leaf 8) (.leaf 241)) (.pivot 19 (.pivot 15 (.pivot 10 (.pivot 8 (.leaf 45) (.leaf 209)) (.leaf 93)) (.leaf 241)) (.leaf 97))) (.leaf 95)) (.pivot 14 (.pivot 6 (.pivot 19 (.pivot 15 (.pivot 12 (.leaf 102) (.pivot 8 (.leaf 11) (.leaf 205))) (.leaf 241)) (.leaf 97)) (.leaf 95)) (.leaf 349)))) (.leaf 245)) [4, 2] [11, 0, 1, 3] (by decide +kernel)
theorem forces_009892 : ColourForcesClause fixedClauses [4, 2] [0, 1, 3] := by
  exact colour_tree_join 11 forces_009893 forces_010364
theorem forces_010460 : ColourForcesClause fixedClauses [14, 2] [4, 0, 1, 3] := by
  exact ColourTree.check_sound (.pivot 5 (.pivot 11 (.pivot 20 (.pivot 16 (.leaf 83) (.pivot 6 (.pivot 15 (.leaf 8) (.leaf 17)) (.leaf 16))) (.pivot 18 (.pivot 6 (.leaf 294) (.pivot 16 (.leaf 83) (.leaf 16))) (.leaf 316))) (.pivot 6 (.pivot 15 (.leaf 8) (.pivot 9 (.pivot 18 (.leaf 294) (.leaf 241)) (.leaf 14))) (.leaf 106))) (.pivot 9 (.pivot 18 (.pivot 22 (.pivot 13 (.pivot 7 (.pivot 11 (.pivot 20 (.pivot 16 (.leaf 15) (.pivot 6 (.pivot 15 (.pivot 19 (.pivot 10 (.leaf 21) (.leaf 18)) (.leaf 302)) (.leaf 17)) (.leaf 6))) (.pivot 10 (.pivot 6 (.pivot 15 (.pivot 19 (.leaf 21) (.leaf 46)) (.leaf 283)) (.leaf 6)) (.leaf 18))) (.leaf 184)) (.leaf 193)) (.leaf 154)) (.pivot 7 (.pivot 11 (.pivot 20 (.pivot 16 (.pivot 10 (.pivot 13 (.pivot 12 (.pivot 15 (.pivot 6 (.pivot 19 (.leaf 12) (.leaf 28)) (.leaf 6)) (.leaf 258)) (.leaf 263)) (.leaf 154)) (.leaf 18)) (.leaf 265)) (.leaf 124)) (.leaf 76)) (.leaf 193))) (.pivot 20 (.pivot 11 (.pivot 7 (.pivot 16 (.pivot 10 (.pivot 6 (.pivot 19 (.pivot 15 (.leaf 12) (.leaf 241)) (.leaf 248)) (.leaf 6)) (.leaf 18)) (.leaf 149)) (.leaf 140)) (.leaf 184)) (.leaf 316))) (.leaf 252))) [14, 2] [4, 0, 1, 3] (by decide +kernel)
theorem forces_010555 : ColourForcesClause fixedClauses [2] [14, 4, 0, 1, 3] := by
  exact ColourTree.check_sound (.pivot 5 (.pivot 18 (.pivot 9 (.pivot 22 (.pivot 13 (.pivot 15 (.pivot 6 (.pivot 10 (.pivot 19 (.leaf 21) (.leaf 68)) (.pivot 20 (.pivot 11 (.pivot 7 (.pivot 16 (.leaf 15) (.leaf 155)) (.leaf 220)) (.leaf 93)) (.leaf 94))) (.pivot 16 (.pivot 20 (.pivot 11 (.pivot 7 (.leaf 15) (.leaf 0)) (.leaf 106)) (.leaf 114)) (.leaf 16))) (.leaf 10)) (.pivot 20 (.pivot 15 (.pivot 19 (.pivot 6 (.pivot 10 (.pivot 7 (.pivot 11 (.pivot 16 (.leaf 12) (.leaf 155)) (.leaf 103)) (.leaf 143)) (.leaf 96)) (.leaf 115)) (.leaf 68)) (.leaf 10)) (.leaf 104))) (.leaf 88)) (.pivot 11 (.pivot 16 (.pivot 20 (.pivot 7 (.pivot 10 (.pivot 15 (.pivot 19 (.pivot 6 (.leaf 12) (.leaf 3)) (.leaf 68)) (.leaf 10)) (.leaf 225)) (.leaf 139)) (.leaf 114)) (.leaf 25)) (.leaf 245))) (.leaf 222)) (.pivot 18 (.pivot 9 (.pivot 22 (.pivot 13 (.pivot 15 (.pivot 6 (.pivot 10 (.pivot 19 (.leaf 21) (.leaf 68)) (.leaf 18)) (.leaf 6)) (.leaf 10)) (.leaf 154)) (.leaf 88)) (.leaf 252)) (.leaf 222))) [2] [14, 4, 0, 1, 3] (by decide +kernel)

#print axioms forces_010347
#print axioms forces_010229
#print axioms forces_010091
#print axioms forces_009893
#print axioms forces_010364
#print axioms forces_009892
#print axioms forces_010460
#print axioms forces_010555
end FiniteTopology.R865TenTargetReplay.SplitMixed009_106
