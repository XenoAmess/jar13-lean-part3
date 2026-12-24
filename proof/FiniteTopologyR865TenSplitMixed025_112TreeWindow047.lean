module

public import FiniteTopologyR865TenSplitMixed025_112TreeData
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow046

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed025_112
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_010626 : ColourForcesClause fixedClauses [0, 6, 4, 5] [1, 3] := by
  exact colour_tree_join 2 forces_010627 forces_011042
theorem forces_011105 : ColourForcesClause fixedClauses [8, 12, 6, 4, 5] [0, 1, 3] := by
  exact ColourTree.check_sound (.pivot 10 (.leaf 15) (.pivot 13 (.leaf 38) (.pivot 2 (.pivot 22 (.leaf 96) (.pivot 16 (.pivot 14 (.leaf 129) (.pivot 18 (.leaf 118) (.pivot 20 (.pivot 9 (.leaf 9) (.pivot 17 (.leaf 14) (.pivot 21 (.leaf 89) (.leaf 57)))) (.pivot 17 (.leaf 14) (.pivot 15 (.pivot 9 (.leaf 9) (.pivot 21 (.leaf 89) (.leaf 57))) (.leaf 27)))))) (.pivot 11 (.pivot 7 (.pivot 18 (.leaf 198) (.pivot 14 (.leaf 129) (.pivot 9 (.leaf 9) (.pivot 19 (.pivot 17 (.leaf 14) (.pivot 15 (.pivot 21 (.leaf 77) (.leaf 57)) (.leaf 10))) (.leaf 114))))) (.leaf 81)) (.leaf 113)))) (.pivot 14 (.leaf 129) (.pivot 16 (.pivot 17 (.leaf 14) (.pivot 20 (.pivot 9 (.leaf 9) (.pivot 21 (.leaf 89) (.pivot 7 (.pivot 11 (.pivot 22 (.leaf 96) (.pivot 18 (.leaf 118) (.leaf 57))) (.leaf 102)) (.leaf 3)))) (.leaf 191))) (.leaf 344)))))) [8, 12, 6, 4, 5] [0, 1, 3] (by decide +kernel)
theorem forces_011174 : ColourForcesClause fixedClauses [12, 6, 4, 5] [8, 0, 1, 3] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 11 (.pivot 10 (.leaf 239) (.pivot 14 (.leaf 129) (.pivot 2 (.pivot 22 (.leaf 96) (.pivot 18 (.leaf 237) (.pivot 16 (.pivot 20 (.pivot 9 (.leaf 11) (.pivot 13 (.leaf 37) (.pivot 17 (.leaf 127) (.pivot 21 (.leaf 89) (.leaf 57))))) (.pivot 15 (.pivot 9 (.leaf 11) (.pivot 13 (.leaf 38) (.pivot 19 (.pivot 17 (.leaf 127) (.pivot 21 (.leaf 89) (.leaf 57))) (.leaf 28)))) (.leaf 8))) (.pivot 19 (.pivot 15 (.pivot 20 (.pivot 9 (.leaf 264) (.pivot 13 (.leaf 37) (.pivot 17 (.leaf 238) (.pivot 21 (.leaf 89) (.leaf 57))))) (.pivot 9 (.leaf 304) (.pivot 13 (.leaf 38) (.pivot 17 (.leaf 238) (.pivot 21 (.leaf 89) (.leaf 57)))))) (.leaf 8)) (.leaf 114))))) (.pivot 9 (.leaf 304) (.leaf 1))))) (.pivot 10 (.leaf 246) (.pivot 14 (.leaf 129) (.leaf 159)))) (.leaf 0)) [12, 6, 4, 5] [8, 0, 1, 3] (by decide +kernel)
theorem forces_011104 : ColourForcesClause fixedClauses [12, 6, 4, 5] [0, 1, 3] := by
  exact colour_tree_join 8 forces_011105 forces_011174
theorem forces_011243 : ColourForcesClause fixedClauses [10, 2, 6, 4, 5] [12, 0, 1, 3] := by
  exact ColourTree.check_sound (.pivot 16 (.leaf 115) (.pivot 8 (.leaf 15) (.pivot 20 (.pivot 7 (.pivot 11 (.leaf 259) (.leaf 20)) (.leaf 0)) (.pivot 7 (.pivot 11 (.pivot 13 (.leaf 104) (.pivot 9 (.leaf 101) (.pivot 19 (.pivot 15 (.pivot 17 (.leaf 109) (.pivot 21 (.leaf 105) (.leaf 67))) (.leaf 8)) (.leaf 21)))) (.leaf 20)) (.leaf 0))))) [10, 2, 6, 4, 5] [12, 0, 1, 3] (by decide +kernel)
theorem forces_011271 : ColourForcesClause fixedClauses [22, 2, 6, 4, 5] [10, 12, 0, 1, 3] := by
  exact ColourTree.check_sound (.pivot 20 (.leaf 97) (.pivot 8 (.pivot 11 (.pivot 7 (.leaf 317) (.pivot 16 (.leaf 121) (.leaf 81))) (.leaf 20)) (.pivot 16 (.leaf 121) (.pivot 7 (.pivot 11 (.pivot 15 (.pivot 19 (.pivot 9 (.leaf 110) (.pivot 13 (.leaf 54) (.pivot 17 (.leaf 111) (.pivot 21 (.leaf 100) (.leaf 67))))) (.leaf 21)) (.leaf 8)) (.leaf 20)) (.leaf 0))))) [22, 2, 6, 4, 5] [10, 12, 0, 1, 3] (by decide +kernel)
theorem forces_011300 : ColourForcesClause fixedClauses [2, 6, 4, 5] [22, 10, 12, 0, 1, 3] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 11 (.pivot 14 (.pivot 16 (.leaf 318) (.pivot 20 (.leaf 137) (.pivot 15 (.pivot 8 (.leaf 79) (.pivot 19 (.pivot 18 (.pivot 9 (.leaf 106) (.pivot 13 (.leaf 53) (.pivot 17 (.leaf 70) (.pivot 21 (.leaf 69) (.leaf 67))))) (.pivot 9 (.leaf 235) (.pivot 13 (.leaf 53) (.pivot 17 (.leaf 319) (.pivot 21 (.leaf 69) (.leaf 67)))))) (.leaf 21))) (.leaf 10)))) (.pivot 15 (.pivot 18 (.pivot 20 (.leaf 257) (.pivot 8 (.leaf 198) (.pivot 19 (.pivot 16 (.leaf 118) (.pivot 9 (.leaf 106) (.pivot 13 (.leaf 107) (.pivot 17 (.leaf 70) (.pivot 21 (.leaf 108) (.leaf 67)))))) (.leaf 21)))) (.pivot 16 (.pivot 8 (.pivot 9 (.leaf 9) (.pivot 13 (.leaf 263) (.pivot 17 (.leaf 14) (.pivot 21 (.leaf 77) (.leaf 57))))) (.pivot 19 (.pivot 20 (.pivot 9 (.leaf 11) (.pivot 13 (.leaf 37) (.pivot 17 (.leaf 127) (.pivot 21 (.leaf 90) (.leaf 57))))) (.pivot 9 (.leaf 11) (.pivot 13 (.leaf 263) (.pivot 17 (.leaf 127) (.pivot 21 (.leaf 262) (.leaf 57)))))) (.leaf 21))) (.pivot 19 (.pivot 8 (.pivot 20 (.pivot 9 (.leaf 9) (.pivot 13 (.leaf 37) (.pivot 17 (.leaf 14) (.pivot 21 (.leaf 77) (.leaf 57))))) (.pivot 9 (.leaf 9) (.pivot 13 (.leaf 303) (.pivot 17 (.leaf 14) (.pivot 21 (.leaf 77) (.leaf 57)))))) (.pivot 20 (.pivot 9 (.leaf 264) (.pivot 13 (.leaf 37) (.pivot 17 (.leaf 258) (.pivot 21 (.leaf 90) (.leaf 57))))) (.leaf 56))) (.leaf 21)))) (.leaf 25))) (.leaf 20)) (.leaf 82)) [2, 6, 4, 5] [22, 10, 12, 0, 1, 3] (by decide +kernel)
theorem forces_011270 : ColourForcesClause fixedClauses [2, 6, 4, 5] [10, 12, 0, 1, 3] := by
  exact colour_tree_join 22 forces_011271 forces_011300

#print axioms forces_010626
#print axioms forces_011105
#print axioms forces_011174
#print axioms forces_011104
#print axioms forces_011243
#print axioms forces_011271
#print axioms forces_011300
#print axioms forces_011270
end FiniteTopology.R865TenTargetReplay.SplitMixed025_112
