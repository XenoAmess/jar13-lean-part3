module

public import FiniteTopologyR865TenSplitMixed028_003TreeData
public import FiniteTopologyR865TenSplitMixed028_003TreeWindow032
public import FiniteTopologyR865TenSplitMixed028_003TreeWindow031
public import FiniteTopologyR865TenSplitMixed028_003TreeWindow027

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed028_003
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_008641 : ColourForcesClause fixedClauses [2, 7, 4] [14, 6, 5, 3] := by
  exact ColourTree.check_sound (.pivot 0 (.pivot 10 (.pivot 1 (.pivot 18 (.pivot 8 (.leaf 3) (.pivot 17 (.leaf 127) (.leaf 66))) (.leaf 55)) (.pivot 18 (.pivot 17 (.leaf 127) (.leaf 66)) (.leaf 55))) (.pivot 18 (.pivot 1 (.pivot 15 (.pivot 8 (.pivot 20 (.leaf 31) (.leaf 67)) (.leaf 17)) (.leaf 25)) (.pivot 15 (.pivot 17 (.leaf 7) (.leaf 66)) (.leaf 25))) (.leaf 55))) (.pivot 1 (.pivot 10 (.pivot 17 (.pivot 20 (.pivot 13 (.pivot 19 (.leaf 168) (.pivot 9 (.leaf 1) (.pivot 16 (.leaf 4) (.pivot 12 (.leaf 96) (.pivot 8 (.pivot 11 (.pivot 15 (.pivot 18 (.leaf 72) (.leaf 55)) (.leaf 51)) (.leaf 281)) (.leaf 56)))))) (.pivot 19 (.leaf 172) (.leaf 218))) (.leaf 67)) (.leaf 66)) (.pivot 17 (.pivot 20 (.pivot 19 (.leaf 172) (.pivot 16 (.leaf 249) (.leaf 214))) (.leaf 67)) (.leaf 66))) (.pivot 19 (.pivot 16 (.pivot 15 (.pivot 18 (.pivot 8 (.pivot 11 (.pivot 9 (.pivot 12 (.leaf 68) (.pivot 20 (.pivot 10 (.pivot 13 (.pivot 17 (.leaf 72) (.leaf 66)) (.leaf 194)) (.leaf 261)) (.leaf 67))) (.pivot 17 (.pivot 10 (.pivot 13 (.pivot 20 (.leaf 72) (.leaf 67)) (.leaf 270)) (.leaf 282)) (.leaf 66))) (.pivot 9 (.pivot 12 (.pivot 20 (.pivot 10 (.pivot 13 (.pivot 17 (.leaf 77) (.leaf 66)) (.leaf 104)) (.leaf 263)) (.leaf 67)) (.leaf 12)) (.leaf 74))) (.pivot 17 (.pivot 12 (.pivot 9 (.pivot 10 (.pivot 13 (.pivot 20 (.leaf 77) (.leaf 67)) (.leaf 198)) (.leaf 17)) (.leaf 0)) (.leaf 195)) (.leaf 66))) (.leaf 55)) (.leaf 51)) (.leaf 122)) (.leaf 197)))) [2, 7, 4] [14, 6, 5, 3] (by decide +kernel)
theorem forces_008764 : ColourForcesClause fixedClauses [7, 4] [2, 14, 6, 5, 3] := by
  exact ColourTree.check_sound (.pivot 0 (.pivot 1 (.pivot 18 (.pivot 15 (.pivot 8 (.pivot 11 (.pivot 16 (.leaf 10) (.pivot 19 (.leaf 21) (.pivot 12 (.leaf 12) (.pivot 9 (.leaf 0) (.pivot 10 (.pivot 13 (.pivot 17 (.pivot 20 (.leaf 72) (.leaf 67)) (.leaf 66)) (.leaf 218)) (.leaf 214)))))) (.pivot 16 (.leaf 10) (.pivot 19 (.leaf 21) (.leaf 281)))) (.pivot 19 (.leaf 21) (.pivot 11 (.pivot 16 (.leaf 10) (.leaf 56)) (.leaf 281)))) (.leaf 51)) (.leaf 55)) (.pivot 18 (.pivot 15 (.pivot 19 (.pivot 16 (.pivot 8 (.pivot 11 (.pivot 9 (.pivot 12 (.leaf 68) (.pivot 20 (.pivot 10 (.pivot 13 (.pivot 17 (.leaf 72) (.leaf 66)) (.leaf 96)) (.leaf 186)) (.leaf 67))) (.pivot 17 (.pivot 10 (.pivot 13 (.pivot 20 (.leaf 72) (.leaf 67)) (.leaf 226)) (.leaf 1)) (.leaf 52))) (.pivot 9 (.pivot 12 (.pivot 20 (.pivot 10 (.pivot 13 (.pivot 17 (.leaf 77) (.leaf 66)) (.leaf 104)) (.leaf 263)) (.leaf 67)) (.leaf 203)) (.leaf 269))) (.pivot 17 (.pivot 12 (.pivot 9 (.pivot 10 (.pivot 13 (.pivot 20 (.leaf 77) (.leaf 67)) (.leaf 198)) (.leaf 17)) (.leaf 207)) (.leaf 204)) (.leaf 66))) (.leaf 158)) (.leaf 206)) (.leaf 51)) (.leaf 55))) (.leaf 32)) [7, 4] [2, 14, 6, 5, 3] (by decide +kernel)
theorem forces_008640 : ColourForcesClause fixedClauses [7, 4] [14, 6, 5, 3] := by
  exact colour_tree_join 2 forces_008641 forces_008764
theorem forces_008859 : ColourForcesClause fixedClauses [4] [7, 14, 6, 5, 3] := by
  exact ColourTree.check_sound (.pivot 2 (.pivot 10 (.pivot 0 (.pivot 8 (.leaf 3) (.leaf 69)) (.pivot 1 (.pivot 13 (.pivot 17 (.pivot 20 (.pivot 16 (.leaf 4) (.pivot 12 (.leaf 96) (.leaf 71))) (.leaf 67)) (.leaf 66)) (.leaf 80)) (.pivot 13 (.pivot 17 (.pivot 20 (.pivot 8 (.pivot 11 (.pivot 15 (.pivot 18 (.leaf 72) (.leaf 55)) (.leaf 51)) (.leaf 152)) (.leaf 69)) (.leaf 67)) (.leaf 66)) (.leaf 80)))) (.leaf 46)) (.pivot 0 (.pivot 1 (.pivot 8 (.pivot 11 (.pivot 18 (.pivot 15 (.pivot 12 (.leaf 12) (.pivot 16 (.leaf 10) (.leaf 71))) (.leaf 51)) (.leaf 55)) (.leaf 152)) (.leaf 69)) (.pivot 8 (.pivot 11 (.pivot 18 (.pivot 15 (.pivot 12 (.pivot 9 (.pivot 16 (.pivot 19 (.leaf 68) (.leaf 206)) (.leaf 158)) (.leaf 277)) (.leaf 276)) (.leaf 51)) (.leaf 55)) (.leaf 152)) (.leaf 69))) (.leaf 32))) [4] [7, 14, 6, 5, 3] (by decide +kernel)
theorem forces_008639 : ColourForcesClause fixedClauses [4] [14, 6, 5, 3] := by
  exact colour_tree_join 7 forces_008640 forces_008859
theorem forces_008209 : ColourForcesClause fixedClauses [4] [6, 5, 3] := by
  exact colour_tree_join 14 forces_008210 forces_008639
theorem forces_007303 : ColourForcesClause fixedClauses [4] [5, 3] := by
  exact colour_tree_join 6 forces_007304 forces_008209
theorem forces_005583 : ColourForcesClause fixedClauses [4] [3] := by
  exact colour_tree_join 5 forces_005584 forces_007303

#print axioms forces_008641
#print axioms forces_008764
#print axioms forces_008640
#print axioms forces_008859
#print axioms forces_008639
#print axioms forces_008209
#print axioms forces_007303
#print axioms forces_005583
end FiniteTopology.R865TenTargetReplay.SplitMixed028_003
