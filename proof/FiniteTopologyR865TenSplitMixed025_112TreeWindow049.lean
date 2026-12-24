module

public import FiniteTopologyR865TenSplitMixed025_112TreeData
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow048

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed025_112
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_011583 : ColourForcesClause fixedClauses [15, 1, 0, 4, 5] [7, 2, 6, 3] := by
  exact ColourTree.check_sound (.pivot 10 (.pivot 14 (.pivot 13 (.leaf 39) (.pivot 9 (.leaf 138) (.pivot 21 (.leaf 168) (.pivot 17 (.leaf 32) (.pivot 22 (.pivot 12 (.leaf 25) (.pivot 20 (.leaf 29) (.pivot 8 (.leaf 8) (.pivot 16 (.leaf 10) (.leaf 67))))) (.leaf 380)))))) (.leaf 66)) (.leaf 75)) [15, 1, 0, 4, 5] [7, 2, 6, 3] (by decide +kernel)
theorem forces_011606 : ColourForcesClause fixedClauses [1, 0, 4, 5] [15, 7, 2, 6, 3] := by
  exact ColourTree.check_sound (.pivot 10 (.pivot 14 (.pivot 11 (.pivot 19 (.pivot 9 (.leaf 160) (.pivot 13 (.leaf 34) (.pivot 17 (.leaf 161) (.pivot 21 (.leaf 98) (.pivot 22 (.pivot 16 (.leaf 113) (.pivot 8 (.leaf 159) (.pivot 12 (.leaf 20) (.pivot 20 (.leaf 26) (.leaf 67))))) (.leaf 61)))))) (.pivot 9 (.leaf 160) (.pivot 13 (.leaf 34) (.pivot 22 (.pivot 18 (.pivot 16 (.leaf 113) (.pivot 17 (.leaf 161) (.pivot 21 (.leaf 98) (.pivot 8 (.leaf 159) (.pivot 12 (.leaf 20) (.pivot 20 (.leaf 26) (.leaf 67))))))) (.leaf 51)) (.leaf 61))))) (.pivot 19 (.pivot 9 (.leaf 164) (.pivot 13 (.leaf 35) (.pivot 22 (.pivot 18 (.pivot 16 (.leaf 114) (.pivot 17 (.leaf 165) (.pivot 21 (.leaf 99) (.pivot 8 (.leaf 163) (.pivot 12 (.leaf 21) (.pivot 20 (.leaf 28) (.leaf 67))))))) (.leaf 51)) (.leaf 61)))) (.pivot 22 (.pivot 18 (.pivot 8 (.pivot 9 (.leaf 9) (.pivot 13 (.leaf 78) (.pivot 17 (.leaf 14) (.pivot 21 (.leaf 162) (.leaf 132))))) (.pivot 12 (.pivot 9 (.leaf 139) (.pivot 13 (.leaf 38) (.pivot 17 (.leaf 141) (.pivot 21 (.leaf 89) (.leaf 132))))) (.pivot 16 (.pivot 20 (.pivot 9 (.leaf 11) (.pivot 13 (.leaf 37) (.pivot 17 (.leaf 127) (.pivot 21 (.leaf 90) (.leaf 132))))) (.pivot 9 (.leaf 11) (.pivot 13 (.leaf 166) (.pivot 17 (.leaf 127) (.pivot 21 (.leaf 167) (.leaf 132)))))) (.pivot 20 (.pivot 9 (.leaf 140) (.pivot 13 (.leaf 37) (.pivot 17 (.leaf 142) (.pivot 21 (.leaf 90) (.leaf 132))))) (.leaf 71))))) (.leaf 51)) (.leaf 61)))) (.leaf 66)) (.leaf 47)) [1, 0, 4, 5] [15, 7, 2, 6, 3] (by decide +kernel)
theorem forces_011582 : ColourForcesClause fixedClauses [1, 0, 4, 5] [7, 2, 6, 3] := by
  exact colour_tree_join 15 forces_011583 forces_011606
theorem forces_011458 : ColourForcesClause fixedClauses [1, 0, 4, 5] [2, 6, 3] := by
  exact colour_tree_join 7 forces_011459 forces_011582
theorem forces_011456 : ColourForcesClause fixedClauses [1, 0, 4, 5] [6, 3] := by
  exact colour_tree_join 2 forces_011457 forces_011458
theorem forces_011732 : ColourForcesClause fixedClauses [11, 7, 2, 0, 4, 5] [1, 6, 3] := by
  exact ColourTree.check_sound (.pivot 12 (.leaf 310) (.pivot 15 (.pivot 8 (.leaf 197) (.pivot 16 (.leaf 261) (.pivot 20 (.leaf 311) (.pivot 19 (.pivot 13 (.leaf 102) (.pivot 9 (.leaf 3) (.pivot 17 (.leaf 12) (.pivot 21 (.leaf 103) (.leaf 67))))) (.pivot 9 (.leaf 3) (.pivot 13 (.leaf 102) (.pivot 10 (.pivot 17 (.leaf 12) (.pivot 21 (.leaf 103) (.leaf 67))) (.leaf 301)))))))) (.pivot 10 (.pivot 14 (.pivot 16 (.leaf 261) (.pivot 20 (.leaf 311) (.pivot 8 (.leaf 197) (.pivot 19 (.pivot 9 (.leaf 3) (.pivot 13 (.leaf 102) (.pivot 17 (.leaf 12) (.pivot 21 (.leaf 103) (.leaf 67))))) (.pivot 9 (.leaf 3) (.pivot 13 (.leaf 102) (.pivot 18 (.pivot 17 (.leaf 12) (.pivot 21 (.leaf 103) (.leaf 67))) (.leaf 51)))))))) (.pivot 8 (.leaf 197) (.leaf 366))) (.leaf 47)))) [11, 7, 2, 0, 4, 5] [1, 6, 3] (by decide +kernel)
theorem forces_011795 : ColourForcesClause fixedClauses [7, 2, 0, 4, 5] [11, 1, 6, 3] := by
  exact ColourTree.check_sound (.pivot 8 (.leaf 197) (.pivot 12 (.pivot 14 (.pivot 10 (.leaf 420) (.pivot 9 (.leaf 3) (.pivot 13 (.leaf 38) (.leaf 291)))) (.leaf 65)) (.pivot 10 (.pivot 14 (.pivot 19 (.pivot 16 (.leaf 261) (.pivot 20 (.leaf 284) (.pivot 9 (.leaf 3) (.pivot 13 (.leaf 173) (.pivot 17 (.leaf 12) (.pivot 21 (.leaf 179) (.leaf 67))))))) (.pivot 15 (.pivot 16 (.leaf 261) (.pivot 20 (.leaf 376) (.pivot 18 (.pivot 22 (.pivot 13 (.leaf 33) (.pivot 9 (.leaf 3) (.pivot 17 (.leaf 12) (.pivot 21 (.leaf 377) (.leaf 67))))) (.leaf 122)) (.leaf 174)))) (.pivot 18 (.pivot 22 (.pivot 16 (.leaf 261) (.pivot 20 (.leaf 414) (.pivot 9 (.leaf 3) (.pivot 13 (.leaf 389) (.pivot 17 (.leaf 12) (.pivot 21 (.leaf 415) (.leaf 67))))))) (.leaf 61)) (.leaf 51)))) (.leaf 65)) (.leaf 299)))) [7, 2, 0, 4, 5] [11, 1, 6, 3] (by decide +kernel)
theorem forces_011731 : ColourForcesClause fixedClauses [7, 2, 0, 4, 5] [1, 6, 3] := by
  exact colour_tree_join 11 forces_011732 forces_011795

#print axioms forces_011583
#print axioms forces_011606
#print axioms forces_011582
#print axioms forces_011458
#print axioms forces_011456
#print axioms forces_011732
#print axioms forces_011795
#print axioms forces_011731
end FiniteTopology.R865TenTargetReplay.SplitMixed025_112
