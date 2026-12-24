module

public import FiniteTopologyR865TenSplitMixed009_080TreeData
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow046
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow047

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_080
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_013695 : ColourForcesClause fixedClauses [0, 3, 2] [1, 4] := by
  exact colour_tree_join 5 forces_013696 forces_013775
theorem forces_014369 : ColourForcesClause fixedClauses [7, 14, 9, 3, 2] [0, 1, 4] := by
  exact ColourTree.check_sound (.pivot 13 (.leaf 36) (.pivot 8 (.leaf 2) (.pivot 24 (.pivot 19 (.pivot 18 (.leaf 73) (.pivot 23 (.leaf 64) (.pivot 5 (.pivot 10 (.pivot 15 (.pivot 20 (.leaf 82) (.pivot 6 (.pivot 11 (.pivot 16 (.pivot 21 (.leaf 50) (.leaf 51)) (.leaf 277)) (.leaf 48)) (.leaf 297))) (.pivot 20 (.pivot 6 (.pivot 11 (.pivot 16 (.pivot 21 (.leaf 50) (.leaf 276)) (.leaf 46)) (.leaf 289)) (.leaf 21)) (.pivot 6 (.pivot 11 (.pivot 16 (.pivot 21 (.leaf 50) (.leaf 51)) (.leaf 46)) (.leaf 48)) (.leaf 21)))) (.pivot 6 (.pivot 11 (.pivot 16 (.pivot 21 (.leaf 50) (.leaf 49)) (.leaf 394)) (.leaf 47)) (.leaf 399))) (.pivot 6 (.pivot 11 (.pivot 16 (.pivot 21 (.leaf 50) (.leaf 296)) (.leaf 232)) (.leaf 298)) (.leaf 0))))) (.pivot 11 (.pivot 6 (.pivot 23 (.leaf 64) (.pivot 18 (.leaf 73) (.pivot 21 (.pivot 16 (.pivot 5 (.pivot 10 (.pivot 15 (.pivot 20 (.leaf 8) (.leaf 303)) (.leaf 27)) (.leaf 396)) (.leaf 100)) (.leaf 158)) (.leaf 299)))) (.leaf 134)) (.leaf 301))) (.pivot 5 (.pivot 10 (.pivot 20 (.pivot 18 (.leaf 73) (.pivot 23 (.leaf 64) (.pivot 15 (.pivot 19 (.pivot 6 (.pivot 11 (.pivot 16 (.pivot 21 (.leaf 8) (.leaf 156)) (.leaf 311)) (.leaf 135)) (.leaf 309)) (.pivot 6 (.pivot 11 (.pivot 16 (.pivot 21 (.leaf 8) (.leaf 156)) (.leaf 158)) (.leaf 135)) (.leaf 134))) (.leaf 307)))) (.leaf 32)) (.leaf 31)) (.leaf 313))))) [7, 14, 9, 3, 2] [0, 1, 4] (by decide +kernel)
theorem forces_014483 : ColourForcesClause fixedClauses [12, 14, 9, 3, 2] [7, 0, 1, 4] := by
  exact ColourTree.check_sound (.pivot 8 (.leaf 75) (.pivot 13 (.leaf 37) (.pivot 19 (.pivot 24 (.pivot 18 (.leaf 74) (.pivot 10 (.pivot 5 (.pivot 23 (.leaf 65) (.pivot 15 (.pivot 20 (.leaf 82) (.pivot 6 (.pivot 11 (.pivot 16 (.pivot 21 (.leaf 50) (.leaf 51)) (.leaf 277)) (.leaf 48)) (.leaf 297))) (.pivot 20 (.pivot 6 (.pivot 11 (.pivot 16 (.pivot 21 (.leaf 50) (.leaf 276)) (.leaf 46)) (.leaf 289)) (.leaf 21)) (.pivot 6 (.pivot 11 (.pivot 16 (.pivot 21 (.leaf 50) (.leaf 51)) (.leaf 46)) (.leaf 48)) (.leaf 21))))) (.pivot 6 (.pivot 11 (.pivot 16 (.pivot 21 (.leaf 50) (.leaf 296)) (.leaf 232)) (.leaf 298)) (.leaf 0))) (.pivot 16 (.pivot 6 (.pivot 11 (.pivot 21 (.leaf 50) (.leaf 49)) (.leaf 47)) (.leaf 399)) (.leaf 394)))) (.pivot 5 (.pivot 10 (.pivot 18 (.leaf 74) (.pivot 15 (.pivot 20 (.pivot 23 (.leaf 65) (.pivot 6 (.pivot 11 (.pivot 16 (.pivot 21 (.leaf 8) (.leaf 156)) (.leaf 311)) (.leaf 135)) (.leaf 309))) (.leaf 32)) (.leaf 307))) (.leaf 31)) (.leaf 313))) (.pivot 10 (.pivot 5 (.pivot 20 (.pivot 18 (.leaf 74) (.pivot 15 (.pivot 23 (.leaf 65) (.pivot 24 (.pivot 6 (.pivot 11 (.pivot 16 (.pivot 21 (.leaf 8) (.leaf 299)) (.leaf 158)) (.leaf 301)) (.leaf 134)) (.pivot 6 (.pivot 11 (.pivot 16 (.pivot 21 (.leaf 8) (.leaf 156)) (.leaf 158)) (.leaf 135)) (.leaf 134)))) (.leaf 27))) (.leaf 303)) (.leaf 100)) (.leaf 396))))) [12, 14, 9, 3, 2] [7, 0, 1, 4] (by decide +kernel)
theorem forces_014600 : ColourForcesClause fixedClauses [22, 5, 24, 19, 14, 9, 3, 2] [12, 7, 0, 1, 4] := by
  exact ColourTree.check_sound (.pivot 10 (.pivot 8 (.leaf 79) (.pivot 20 (.pivot 18 (.leaf 78) (.pivot 15 (.leaf 82) (.pivot 13 (.leaf 80) (.pivot 11 (.pivot 21 (.pivot 23 (.leaf 67) (.pivot 6 (.pivot 16 (.leaf 50) (.leaf 46)) (.leaf 21))) (.leaf 269)) (.leaf 289))))) (.pivot 13 (.leaf 80) (.pivot 6 (.pivot 11 (.pivot 18 (.leaf 78) (.pivot 16 (.pivot 21 (.leaf 50) (.leaf 51)) (.leaf 265))) (.leaf 48)) (.leaf 266))))) (.pivot 6 (.pivot 11 (.pivot 8 (.leaf 79) (.pivot 13 (.leaf 80) (.pivot 16 (.pivot 21 (.leaf 50) (.leaf 49)) (.leaf 394)))) (.leaf 47)) (.leaf 339))) [22, 5, 24, 19, 14, 9, 3, 2] [12, 7, 0, 1, 4] (by decide +kernel)
theorem forces_014647 : ColourForcesClause fixedClauses [5, 24, 19, 14, 9, 3, 2] [22, 12, 7, 0, 1, 4] := by
  exact ColourTree.check_sound (.pivot 10 (.pivot 17 (.pivot 13 (.leaf 35) (.pivot 15 (.pivot 20 (.leaf 82) (.pivot 23 (.leaf 63) (.pivot 8 (.leaf 77) (.pivot 6 (.pivot 16 (.pivot 11 (.pivot 21 (.leaf 50) (.leaf 51)) (.leaf 48)) (.leaf 265)) (.leaf 266))))) (.pivot 8 (.leaf 77) (.pivot 20 (.pivot 11 (.pivot 23 (.leaf 63) (.pivot 21 (.pivot 6 (.pivot 16 (.leaf 50) (.leaf 46)) (.leaf 21)) (.leaf 269))) (.leaf 289)) (.pivot 6 (.pivot 11 (.pivot 16 (.pivot 21 (.leaf 50) (.leaf 51)) (.leaf 46)) (.leaf 48)) (.leaf 21)))))) (.pivot 15 (.pivot 20 (.leaf 82) (.pivot 6 (.pivot 16 (.pivot 11 (.pivot 21 (.leaf 50) (.leaf 51)) (.leaf 48)) (.leaf 265)) (.leaf 266))) (.pivot 20 (.pivot 11 (.pivot 21 (.pivot 6 (.pivot 16 (.leaf 50) (.leaf 46)) (.leaf 21)) (.leaf 269)) (.leaf 336)) (.pivot 6 (.pivot 11 (.pivot 16 (.pivot 21 (.leaf 50) (.leaf 51)) (.leaf 46)) (.leaf 48)) (.leaf 21))))) (.pivot 6 (.pivot 11 (.pivot 17 (.pivot 16 (.pivot 21 (.leaf 50) (.leaf 49)) (.leaf 393)) (.pivot 16 (.pivot 21 (.leaf 50) (.leaf 49)) (.leaf 393))) (.leaf 47)) (.leaf 339))) [5, 24, 19, 14, 9, 3, 2] [22, 12, 7, 0, 1, 4] (by decide +kernel)
theorem forces_014599 : ColourForcesClause fixedClauses [5, 24, 19, 14, 9, 3, 2] [12, 7, 0, 1, 4] := by
  exact colour_tree_join 22 forces_014600 forces_014647
theorem forces_014736 : ColourForcesClause fixedClauses [24, 19, 14, 9, 3, 2] [5, 12, 7, 0, 1, 4] := by
  exact ColourTree.check_sound (.pivot 11 (.pivot 6 (.pivot 21 (.pivot 16 (.leaf 50) (.leaf 232)) (.leaf 284)) (.leaf 0)) (.leaf 337)) [24, 19, 14, 9, 3, 2] [5, 12, 7, 0, 1, 4] (by decide +kernel)
theorem forces_014598 : ColourForcesClause fixedClauses [24, 19, 14, 9, 3, 2] [12, 7, 0, 1, 4] := by
  exact colour_tree_join 5 forces_014599 forces_014736

#print axioms forces_013695
#print axioms forces_014369
#print axioms forces_014483
#print axioms forces_014600
#print axioms forces_014647
#print axioms forces_014599
#print axioms forces_014736
#print axioms forces_014598
end FiniteTopology.R865TenTargetReplay.SplitMixed009_080
