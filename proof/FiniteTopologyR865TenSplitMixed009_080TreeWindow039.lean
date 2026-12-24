module

public import FiniteTopologyR865TenSplitMixed009_080TreeData
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow038

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_080
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_011413 : ColourForcesClause fixedClauses [21, 15, 8, 12, 5, 11, 4] [0, 1, 3, 2] := by
  exact colour_tree_join 9 forces_011414 forces_011497
theorem forces_011624 : ColourForcesClause fixedClauses [15, 8, 12, 5, 11, 4] [21, 0, 1, 3, 2] := by
  exact ColourTree.check_sound (.pivot 22 (.pivot 20 (.pivot 10 (.pivot 7 (.pivot 17 (.leaf 10) (.pivot 18 (.pivot 13 (.pivot 23 (.leaf 110) (.leaf 72)) (.leaf 43)) (.leaf 76))) (.pivot 18 (.pivot 9 (.pivot 13 (.pivot 23 (.leaf 110) (.leaf 72)) (.leaf 43)) (.pivot 14 (.pivot 6 (.pivot 13 (.pivot 23 (.leaf 110) (.leaf 72)) (.leaf 43)) (.leaf 1)) (.leaf 240))) (.leaf 73))) (.leaf 49)) (.leaf 51)) (.leaf 189)) [15, 8, 12, 5, 11, 4] [21, 0, 1, 3, 2] (by decide +kernel)
theorem forces_011412 : ColourForcesClause fixedClauses [15, 8, 12, 5, 11, 4] [0, 1, 3, 2] := by
  exact colour_tree_join 21 forces_011413 forces_011624
theorem forces_011657 : ColourForcesClause fixedClauses [8, 12, 5, 11, 4] [15, 0, 1, 3, 2] := by
  exact ColourTree.check_sound (.pivot 9 (.pivot 18 (.pivot 22 (.pivot 16 (.pivot 6 (.pivot 21 (.pivot 7 (.pivot 17 (.leaf 12) (.leaf 69)) (.leaf 68)) (.pivot 13 (.pivot 23 (.pivot 7 (.pivot 17 (.leaf 53) (.leaf 69)) (.leaf 68)) (.leaf 72)) (.leaf 43))) (.leaf 21)) (.leaf 46)) (.pivot 10 (.pivot 20 (.pivot 6 (.pivot 16 (.pivot 21 (.pivot 13 (.pivot 23 (.leaf 33) (.leaf 67)) (.leaf 80)) (.leaf 189)) (.leaf 46)) (.leaf 21)) (.leaf 25)) (.leaf 24))) (.leaf 38)) (.pivot 14 (.pivot 18 (.pivot 22 (.pivot 16 (.pivot 6 (.pivot 21 (.pivot 7 (.pivot 17 (.leaf 12) (.leaf 69)) (.leaf 68)) (.pivot 13 (.pivot 23 (.pivot 7 (.pivot 17 (.leaf 53) (.leaf 69)) (.leaf 68)) (.leaf 72)) (.leaf 43))) (.leaf 21)) (.leaf 46)) (.pivot 10 (.pivot 20 (.pivot 6 (.pivot 16 (.pivot 21 (.pivot 13 (.pivot 23 (.leaf 33) (.leaf 67)) (.leaf 80)) (.leaf 189)) (.leaf 46)) (.leaf 21)) (.leaf 25)) (.leaf 24))) (.leaf 38)) (.pivot 6 (.pivot 16 (.pivot 21 (.pivot 7 (.pivot 17 (.pivot 22 (.leaf 12) (.leaf 245)) (.leaf 69)) (.leaf 68)) (.leaf 255)) (.leaf 46)) (.leaf 21)))) [8, 12, 5, 11, 4] [15, 0, 1, 3, 2] (by decide +kernel)
theorem forces_011411 : ColourForcesClause fixedClauses [8, 12, 5, 11, 4] [0, 1, 3, 2] := by
  exact colour_tree_join 15 forces_011412 forces_011657
theorem forces_011746 : ColourForcesClause fixedClauses [12, 5, 11, 4] [8, 0, 1, 3, 2] := by
  exact ColourTree.check_sound (.pivot 13 (.pivot 15 (.pivot 9 (.pivot 6 (.pivot 16 (.pivot 21 (.pivot 7 (.pivot 17 (.pivot 22 (.leaf 12) (.pivot 10 (.pivot 20 (.leaf 8) (.leaf 25)) (.leaf 24))) (.leaf 77)) (.leaf 2)) (.pivot 22 (.pivot 23 (.pivot 7 (.pivot 17 (.pivot 10 (.pivot 20 (.leaf 10) (.leaf 51)) (.leaf 49)) (.leaf 77)) (.leaf 2)) (.leaf 72)) (.leaf 189))) (.leaf 169)) (.leaf 52)) (.pivot 14 (.pivot 6 (.pivot 16 (.pivot 21 (.pivot 7 (.pivot 17 (.pivot 22 (.leaf 12) (.pivot 10 (.pivot 20 (.leaf 8) (.leaf 25)) (.leaf 24))) (.leaf 77)) (.leaf 2)) (.pivot 22 (.pivot 23 (.pivot 7 (.pivot 17 (.pivot 10 (.pivot 20 (.leaf 10) (.leaf 51)) (.leaf 49)) (.leaf 77)) (.leaf 2)) (.leaf 72)) (.leaf 189))) (.leaf 169)) (.leaf 52)) (.pivot 10 (.pivot 20 (.pivot 6 (.pivot 16 (.pivot 21 (.leaf 8) (.leaf 241)) (.leaf 169)) (.leaf 52)) (.leaf 250)) (.leaf 83)))) (.leaf 28)) (.pivot 20 (.pivot 10 (.pivot 15 (.pivot 21 (.pivot 6 (.pivot 16 (.leaf 8) (.leaf 169)) (.leaf 52)) (.leaf 43)) (.leaf 28)) (.leaf 86)) (.leaf 41))) [12, 5, 11, 4] [8, 0, 1, 3, 2] (by decide +kernel)
theorem forces_011410 : ColourForcesClause fixedClauses [12, 5, 11, 4] [0, 1, 3, 2] := by
  exact colour_tree_join 8 forces_011411 forces_011746
theorem forces_011833 : ColourForcesClause fixedClauses [5, 11, 4] [12, 0, 1, 3, 2] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 13 (.pivot 15 (.pivot 21 (.pivot 9 (.pivot 23 (.pivot 17 (.pivot 10 (.pivot 20 (.pivot 6 (.pivot 16 (.leaf 8) (.pivot 8 (.pivot 18 (.leaf 110) (.leaf 59)) (.leaf 169))) (.pivot 8 (.pivot 18 (.leaf 110) (.leaf 132)) (.leaf 52))) (.leaf 71)) (.leaf 16)) (.pivot 6 (.pivot 16 (.pivot 10 (.pivot 20 (.leaf 8) (.leaf 71)) (.leaf 16)) (.leaf 55)) (.leaf 54))) (.leaf 65)) (.pivot 14 (.pivot 23 (.pivot 17 (.pivot 10 (.pivot 20 (.pivot 6 (.pivot 16 (.leaf 8) (.pivot 8 (.pivot 18 (.leaf 110) (.leaf 59)) (.leaf 169))) (.pivot 8 (.pivot 18 (.leaf 110) (.leaf 132)) (.leaf 52))) (.leaf 71)) (.leaf 16)) (.pivot 6 (.pivot 16 (.pivot 10 (.pivot 20 (.leaf 8) (.leaf 71)) (.leaf 16)) (.leaf 55)) (.leaf 54))) (.leaf 65)) (.pivot 6 (.pivot 16 (.pivot 10 (.pivot 20 (.leaf 8) (.leaf 71)) (.leaf 16)) (.leaf 58)) (.leaf 357)))) (.leaf 188)) (.pivot 6 (.pivot 21 (.pivot 9 (.pivot 16 (.pivot 23 (.pivot 8 (.pivot 18 (.leaf 33) (.leaf 38)) (.leaf 28)) (.leaf 65)) (.leaf 46)) (.pivot 14 (.pivot 8 (.pivot 23 (.pivot 16 (.pivot 18 (.leaf 33) (.leaf 38)) (.leaf 46)) (.leaf 65)) (.leaf 28)) (.leaf 355))) (.leaf 188)) (.leaf 21))) (.leaf 37)) (.pivot 8 (.pivot 6 (.pivot 16 (.pivot 21 (.pivot 15 (.pivot 10 (.pivot 20 (.leaf 8) (.leaf 71)) (.leaf 16)) (.leaf 68)) (.leaf 188)) (.leaf 57)) (.leaf 1)) (.leaf 2))) [5, 11, 4] [12, 0, 1, 3, 2] (by decide +kernel)

#print axioms forces_011413
#print axioms forces_011624
#print axioms forces_011412
#print axioms forces_011657
#print axioms forces_011411
#print axioms forces_011746
#print axioms forces_011410
#print axioms forces_011833
end FiniteTopology.R865TenTargetReplay.SplitMixed009_080
