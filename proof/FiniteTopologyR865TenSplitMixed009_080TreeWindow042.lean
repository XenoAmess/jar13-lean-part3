module

public import FiniteTopologyR865TenSplitMixed009_080TreeData
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow041

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_080
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_012251 : ColourForcesClause fixedClauses [11, 0, 1, 3, 2] [6, 4] := by
  exact colour_tree_join 7 forces_012252 forces_012293
theorem forces_012231 : ColourForcesClause fixedClauses [11, 0, 1, 3, 2] [4] := by
  exact colour_tree_join 6 forces_012232 forces_012251
theorem forces_012399 : ColourForcesClause fixedClauses [5, 0, 1, 3, 2] [11, 4] := by
  exact ColourTree.check_sound (.pivot 10 (.pivot 13 (.leaf 86) (.pivot 12 (.leaf 16) (.pivot 22 (.leaf 24) (.pivot 21 (.leaf 49) (.pivot 16 (.leaf 232) (.pivot 6 (.leaf 0) (.pivot 7 (.leaf 5) (.pivot 17 (.leaf 97) (.leaf 12))))))))) (.pivot 8 (.leaf 3) (.pivot 7 (.leaf 5) (.pivot 20 (.pivot 18 (.leaf 85) (.pivot 13 (.leaf 41) (.pivot 23 (.leaf 42) (.pivot 6 (.leaf 0) (.pivot 16 (.leaf 232) (.pivot 21 (.leaf 51) (.leaf 33))))))) (.pivot 18 (.leaf 85) (.pivot 9 (.pivot 14 (.pivot 13 (.leaf 87) (.pivot 23 (.leaf 249) (.pivot 6 (.leaf 0) (.pivot 16 (.leaf 232) (.pivot 21 (.leaf 389) (.leaf 33)))))) (.pivot 17 (.leaf 97) (.pivot 21 (.pivot 13 (.leaf 43) (.pivot 23 (.leaf 72) (.pivot 6 (.leaf 0) (.pivot 12 (.leaf 188) (.pivot 22 (.leaf 189) (.leaf 53)))))) (.pivot 6 (.leaf 0) (.pivot 16 (.leaf 232) (.pivot 12 (.pivot 13 (.leaf 37) (.pivot 23 (.leaf 65) (.leaf 33))) (.pivot 22 (.pivot 13 (.leaf 80) (.pivot 23 (.leaf 67) (.leaf 33))) (.leaf 12)))))))) (.pivot 17 (.leaf 97) (.pivot 21 (.pivot 13 (.leaf 43) (.pivot 23 (.leaf 72) (.pivot 12 (.leaf 188) (.pivot 22 (.leaf 189) (.leaf 53))))) (.pivot 6 (.leaf 0) (.pivot 16 (.leaf 232) (.pivot 12 (.pivot 13 (.leaf 37) (.pivot 23 (.leaf 65) (.leaf 33))) (.pivot 22 (.pivot 13 (.leaf 80) (.pivot 23 (.leaf 67) (.leaf 33))) (.leaf 12))))))))))))) [5, 0, 1, 3, 2] [11, 4] (by decide +kernel)
theorem forces_012511 : ColourForcesClause fixedClauses [12, 0, 1, 3, 2] [5, 11, 4] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 8 (.leaf 2) (.pivot 6 (.leaf 1) (.pivot 16 (.leaf 57) (.pivot 21 (.leaf 188) (.pivot 15 (.leaf 68) (.pivot 10 (.leaf 16) (.pivot 20 (.leaf 71) (.leaf 8)))))))) (.pivot 13 (.leaf 37) (.pivot 15 (.pivot 6 (.leaf 21) (.pivot 21 (.leaf 188) (.pivot 9 (.pivot 14 (.leaf 355) (.pivot 8 (.leaf 28) (.pivot 23 (.leaf 65) (.pivot 16 (.leaf 46) (.pivot 18 (.leaf 38) (.leaf 33)))))) (.pivot 16 (.leaf 46) (.pivot 23 (.leaf 65) (.pivot 8 (.leaf 28) (.pivot 18 (.leaf 38) (.leaf 33)))))))) (.pivot 21 (.leaf 188) (.pivot 9 (.pivot 14 (.pivot 6 (.leaf 357) (.pivot 16 (.leaf 58) (.pivot 10 (.leaf 16) (.pivot 20 (.leaf 71) (.leaf 8))))) (.pivot 23 (.leaf 65) (.pivot 17 (.pivot 6 (.leaf 54) (.pivot 16 (.leaf 55) (.pivot 10 (.leaf 16) (.pivot 20 (.leaf 71) (.leaf 8))))) (.pivot 10 (.leaf 16) (.pivot 20 (.leaf 71) (.pivot 6 (.pivot 8 (.leaf 52) (.pivot 18 (.leaf 132) (.leaf 110))) (.pivot 16 (.pivot 8 (.leaf 169) (.pivot 18 (.leaf 59) (.leaf 110))) (.leaf 8)))))))) (.pivot 23 (.leaf 65) (.pivot 17 (.pivot 6 (.leaf 54) (.pivot 16 (.leaf 55) (.pivot 10 (.leaf 16) (.pivot 20 (.leaf 71) (.leaf 8))))) (.pivot 10 (.leaf 16) (.pivot 20 (.leaf 71) (.pivot 6 (.pivot 8 (.leaf 52) (.pivot 18 (.leaf 132) (.leaf 110))) (.pivot 16 (.pivot 8 (.leaf 169) (.pivot 18 (.leaf 59) (.leaf 110))) (.leaf 8)))))))))))) [12, 0, 1, 3, 2] [5, 11, 4] (by decide +kernel)
theorem forces_012627 : ColourForcesClause fixedClauses [8, 0, 1, 3, 2] [12, 5, 11, 4] := by
  exact ColourTree.check_sound (.pivot 13 (.pivot 20 (.leaf 41) (.pivot 10 (.leaf 86) (.pivot 15 (.leaf 28) (.pivot 21 (.leaf 43) (.pivot 6 (.leaf 52) (.pivot 16 (.leaf 169) (.leaf 8))))))) (.pivot 15 (.leaf 28) (.pivot 9 (.pivot 14 (.pivot 10 (.leaf 83) (.pivot 20 (.leaf 250) (.pivot 6 (.leaf 52) (.pivot 16 (.leaf 169) (.pivot 21 (.leaf 241) (.leaf 8)))))) (.pivot 6 (.leaf 52) (.pivot 16 (.leaf 169) (.pivot 21 (.pivot 22 (.leaf 189) (.pivot 23 (.leaf 72) (.pivot 7 (.leaf 2) (.pivot 17 (.leaf 77) (.pivot 10 (.leaf 49) (.pivot 20 (.leaf 51) (.leaf 10))))))) (.pivot 7 (.leaf 2) (.pivot 17 (.leaf 77) (.pivot 22 (.pivot 10 (.leaf 24) (.pivot 20 (.leaf 25) (.leaf 8))) (.leaf 12)))))))) (.pivot 6 (.leaf 52) (.pivot 16 (.leaf 169) (.pivot 21 (.pivot 22 (.leaf 189) (.pivot 23 (.leaf 72) (.pivot 7 (.leaf 2) (.pivot 17 (.leaf 77) (.pivot 10 (.leaf 49) (.pivot 20 (.leaf 51) (.leaf 10))))))) (.pivot 7 (.leaf 2) (.pivot 17 (.leaf 77) (.pivot 22 (.pivot 10 (.leaf 24) (.pivot 20 (.leaf 25) (.leaf 8))) (.leaf 12)))))))))) [8, 0, 1, 3, 2] [12, 5, 11, 4] (by decide +kernel)
theorem forces_012715 : ColourForcesClause fixedClauses [15, 0, 1, 3, 2] [8, 12, 5, 11, 4] := by
  exact ColourTree.check_sound (.pivot 9 (.pivot 14 (.pivot 6 (.leaf 21) (.pivot 16 (.leaf 46) (.pivot 21 (.leaf 255) (.pivot 7 (.leaf 68) (.pivot 17 (.leaf 69) (.pivot 22 (.leaf 245) (.leaf 12))))))) (.pivot 18 (.leaf 38) (.pivot 22 (.pivot 10 (.leaf 24) (.pivot 20 (.leaf 25) (.pivot 6 (.leaf 21) (.pivot 16 (.leaf 46) (.pivot 21 (.leaf 189) (.pivot 13 (.leaf 80) (.pivot 23 (.leaf 67) (.leaf 33)))))))) (.pivot 16 (.leaf 46) (.pivot 6 (.leaf 21) (.pivot 21 (.pivot 13 (.leaf 43) (.pivot 23 (.leaf 72) (.pivot 7 (.leaf 68) (.pivot 17 (.leaf 69) (.leaf 53))))) (.pivot 7 (.leaf 68) (.pivot 17 (.leaf 69) (.leaf 12))))))))) (.pivot 18 (.leaf 38) (.pivot 22 (.pivot 10 (.leaf 24) (.pivot 20 (.leaf 25) (.pivot 6 (.leaf 21) (.pivot 16 (.leaf 46) (.pivot 21 (.leaf 189) (.pivot 13 (.leaf 80) (.pivot 23 (.leaf 67) (.leaf 33)))))))) (.pivot 16 (.leaf 46) (.pivot 6 (.leaf 21) (.pivot 21 (.pivot 13 (.leaf 43) (.pivot 23 (.leaf 72) (.pivot 7 (.leaf 68) (.pivot 17 (.leaf 69) (.leaf 53))))) (.pivot 7 (.leaf 68) (.pivot 17 (.leaf 69) (.leaf 12))))))))) [15, 0, 1, 3, 2] [8, 12, 5, 11, 4] (by decide +kernel)
theorem forces_012805 : ColourForcesClause fixedClauses [21, 0, 1, 3, 2] [15, 8, 12, 5, 11, 4] := by
  exact ColourTree.check_sound (.pivot 22 (.leaf 189) (.pivot 20 (.leaf 51) (.pivot 10 (.leaf 49) (.pivot 7 (.pivot 18 (.leaf 73) (.pivot 9 (.pivot 14 (.leaf 240) (.pivot 6 (.leaf 1) (.pivot 13 (.leaf 43) (.pivot 23 (.leaf 72) (.leaf 110))))) (.pivot 13 (.leaf 43) (.pivot 23 (.leaf 72) (.leaf 110))))) (.pivot 17 (.pivot 18 (.leaf 76) (.pivot 13 (.leaf 43) (.pivot 23 (.leaf 72) (.leaf 110)))) (.leaf 10)))))) [21, 0, 1, 3, 2] [15, 8, 12, 5, 11, 4] (by decide +kernel)
theorem forces_012840 : ColourForcesClause fixedClauses [14, 9, 0, 1, 3, 2] [21, 15, 8, 12, 5, 11, 4] := by
  exact ColourTree.check_sound (.pivot 10 (.pivot 16 (.leaf 354) (.pivot 6 (.leaf 338) (.pivot 7 (.leaf 293) (.pivot 17 (.leaf 295) (.pivot 22 (.leaf 24) (.leaf 12)))))) (.pivot 20 (.pivot 6 (.leaf 256) (.pivot 16 (.leaf 247) (.pivot 7 (.leaf 243) (.pivot 17 (.leaf 244) (.pivot 22 (.leaf 25) (.leaf 12)))))) (.pivot 6 (.pivot 7 (.leaf 1) (.pivot 17 (.leaf 54) (.pivot 22 (.leaf 356) (.leaf 10)))) (.pivot 16 (.pivot 7 (.leaf 57) (.pivot 17 (.leaf 55) (.pivot 22 (.leaf 239) (.leaf 10)))) (.leaf 8))))) [14, 9, 0, 1, 3, 2] [21, 15, 8, 12, 5, 11, 4] (by decide +kernel)

#print axioms forces_012251
#print axioms forces_012231
#print axioms forces_012399
#print axioms forces_012511
#print axioms forces_012627
#print axioms forces_012715
#print axioms forces_012805
#print axioms forces_012840
end FiniteTopology.R865TenTargetReplay.SplitMixed009_080
