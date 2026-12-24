module

public import FiniteTopologyR865TenSplitMixed025_112TreeData
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow043

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed025_112
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_010367 : ColourForcesClause fixedClauses [13, 1, 6, 4, 5] [9, 0, 2, 3] := by
  exact ColourTree.check_sound (.pivot 12 (.leaf 38) (.pivot 8 (.pivot 7 (.leaf 303) (.leaf 3)) (.pivot 11 (.pivot 7 (.pivot 16 (.leaf 263) (.pivot 20 (.leaf 37) (.pivot 17 (.pivot 21 (.pivot 10 (.leaf 104) (.pivot 14 (.leaf 53) (.pivot 18 (.leaf 70) (.pivot 22 (.leaf 54) (.leaf 56))))) (.pivot 10 (.leaf 104) (.pivot 14 (.leaf 53) (.pivot 15 (.pivot 19 (.pivot 18 (.leaf 70) (.pivot 22 (.leaf 54) (.leaf 56))) (.leaf 179)) (.leaf 6))))) (.pivot 21 (.pivot 10 (.leaf 104) (.pivot 14 (.leaf 53) (.pivot 19 (.pivot 18 (.leaf 107) (.pivot 22 (.leaf 54) (.leaf 56))) (.leaf 215)))) (.pivot 19 (.pivot 15 (.pivot 10 (.leaf 104) (.pivot 14 (.leaf 53) (.pivot 18 (.leaf 107) (.pivot 22 (.leaf 54) (.leaf 56))))) (.leaf 6)) (.leaf 179)))))) (.leaf 3)) (.leaf 308)))) [13, 1, 6, 4, 5] [9, 0, 2, 3] (by decide +kernel)
theorem forces_010303 : ColourForcesClause fixedClauses [13, 1, 6, 4, 5] [0, 2, 3] := by
  exact colour_tree_join 9 forces_010304 forces_010367
theorem forces_010431 : ColourForcesClause fixedClauses [10, 1, 6, 4, 5] [13, 0, 2, 3] := by
  exact ColourTree.check_sound (.pivot 12 (.pivot 9 (.leaf 101) (.pivot 17 (.leaf 109) (.pivot 21 (.leaf 89) (.pivot 7 (.leaf 246) (.leaf 3))))) (.pivot 8 (.leaf 15) (.pivot 9 (.leaf 101) (.pivot 17 (.leaf 109) (.pivot 7 (.pivot 11 (.pivot 21 (.leaf 105) (.pivot 15 (.pivot 19 (.pivot 16 (.leaf 115) (.pivot 20 (.leaf 259) (.leaf 67))) (.leaf 173)) (.leaf 6))) (.leaf 102)) (.leaf 3)))))) [10, 1, 6, 4, 5] [13, 0, 2, 3] (by decide +kernel)
theorem forces_010463 : ColourForcesClause fixedClauses [14, 1, 6, 4, 5] [10, 13, 0, 2, 3] := by
  exact ColourTree.check_sound (.pivot 12 (.leaf 129) (.pivot 8 (.pivot 11 (.pivot 7 (.pivot 9 (.leaf 9) (.pivot 17 (.leaf 14) (.pivot 15 (.leaf 79) (.leaf 6)))) (.pivot 9 (.leaf 9) (.leaf 3))) (.leaf 102)) (.pivot 21 (.leaf 69) (.pivot 7 (.pivot 11 (.pivot 9 (.leaf 235) (.pivot 15 (.pivot 17 (.leaf 319) (.pivot 19 (.pivot 16 (.leaf 318) (.pivot 20 (.leaf 137) (.leaf 67))) (.leaf 173))) (.leaf 6))) (.leaf 102)) (.leaf 180))))) [14, 1, 6, 4, 5] [10, 13, 0, 2, 3] (by decide +kernel)
theorem forces_010499 : ColourForcesClause fixedClauses [9, 1, 6, 4, 5] [14, 10, 13, 0, 2, 3] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 11 (.pivot 22 (.leaf 110) (.pivot 18 (.leaf 106) (.pivot 15 (.pivot 17 (.pivot 8 (.leaf 9) (.pivot 12 (.leaf 238) (.pivot 16 (.leaf 11) (.pivot 20 (.leaf 258) (.leaf 56))))) (.pivot 19 (.pivot 21 (.pivot 8 (.leaf 9) (.pivot 12 (.leaf 89) (.pivot 16 (.leaf 11) (.pivot 20 (.leaf 90) (.leaf 56))))) (.pivot 8 (.leaf 9) (.pivot 12 (.leaf 304) (.pivot 16 (.leaf 11) (.pivot 20 (.leaf 264) (.leaf 56)))))) (.leaf 173))) (.leaf 33)))) (.leaf 102)) (.leaf 389)) [9, 1, 6, 4, 5] [14, 10, 13, 0, 2, 3] (by decide +kernel)
theorem forces_010540 : ColourForcesClause fixedClauses [1, 6, 4, 5] [9, 14, 10, 13, 0, 2, 3] := by
  exact ColourTree.check_sound (.pivot 11 (.pivot 7 (.pivot 17 (.pivot 22 (.leaf 111) (.pivot 18 (.leaf 70) (.pivot 15 (.pivot 19 (.pivot 21 (.pivot 8 (.leaf 14) (.pivot 12 (.leaf 89) (.pivot 16 (.leaf 127) (.pivot 20 (.leaf 90) (.leaf 56))))) (.pivot 8 (.leaf 14) (.pivot 12 (.leaf 238) (.pivot 16 (.leaf 127) (.pivot 20 (.leaf 258) (.leaf 56)))))) (.leaf 173)) (.leaf 6)))) (.pivot 21 (.pivot 22 (.leaf 100) (.pivot 15 (.pivot 19 (.pivot 18 (.leaf 108) (.pivot 8 (.leaf 77) (.pivot 12 (.leaf 89) (.pivot 16 (.leaf 262) (.pivot 20 (.leaf 90) (.leaf 56)))))) (.leaf 173)) (.leaf 6))) (.pivot 19 (.pivot 15 (.pivot 18 (.pivot 22 (.pivot 8 (.leaf 198) (.pivot 12 (.leaf 96) (.pivot 16 (.leaf 118) (.pivot 20 (.leaf 97) (.leaf 67))))) (.pivot 8 (.leaf 198) (.pivot 12 (.leaf 237) (.pivot 16 (.leaf 118) (.pivot 20 (.leaf 257) (.leaf 67)))))) (.pivot 22 (.pivot 8 (.leaf 317) (.pivot 12 (.leaf 96) (.pivot 16 (.leaf 121) (.pivot 20 (.leaf 97) (.leaf 67))))) (.leaf 57))) (.leaf 6)) (.leaf 173)))) (.leaf 3)) (.leaf 102)) [1, 6, 4, 5] [9, 14, 10, 13, 0, 2, 3] (by decide +kernel)
theorem forces_010498 : ColourForcesClause fixedClauses [1, 6, 4, 5] [14, 10, 13, 0, 2, 3] := by
  exact colour_tree_join 9 forces_010499 forces_010540
theorem forces_010462 : ColourForcesClause fixedClauses [1, 6, 4, 5] [10, 13, 0, 2, 3] := by
  exact colour_tree_join 14 forces_010463 forces_010498

#print axioms forces_010367
#print axioms forces_010303
#print axioms forces_010431
#print axioms forces_010463
#print axioms forces_010499
#print axioms forces_010540
#print axioms forces_010498
#print axioms forces_010462
end FiniteTopology.R865TenTargetReplay.SplitMixed025_112
