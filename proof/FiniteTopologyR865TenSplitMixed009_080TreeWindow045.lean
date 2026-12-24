module

public import FiniteTopologyR865TenSplitMixed009_080TreeData
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow044

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_080
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_013325 : ColourForcesClause fixedClauses [10, 5, 1, 3, 2] [17, 22, 12, 7, 0, 4] := by
  exact colour_tree_join 20 forces_013326 forces_013391
theorem forces_013267 : ColourForcesClause fixedClauses [10, 5, 1, 3, 2] [22, 12, 7, 0, 4] := by
  exact colour_tree_join 17 forces_013268 forces_013325
theorem forces_013219 : ColourForcesClause fixedClauses [10, 5, 1, 3, 2] [12, 7, 0, 4] := by
  exact colour_tree_join 22 forces_013220 forces_013267
theorem forces_013476 : ColourForcesClause fixedClauses [5, 1, 3, 2] [10, 12, 7, 0, 4] := by
  exact ColourTree.check_sound (.pivot 9 (.pivot 14 (.pivot 22 (.pivot 8 (.leaf 79) (.pivot 13 (.leaf 80) (.pivot 18 (.leaf 78) (.pivot 23 (.leaf 67) (.pivot 19 (.pivot 24 (.pivot 17 (.pivot 6 (.leaf 54) (.pivot 11 (.leaf 34) (.pivot 16 (.leaf 55) (.pivot 21 (.leaf 189) (.leaf 33))))) (.pivot 6 (.leaf 356) (.pivot 11 (.leaf 151) (.pivot 16 (.leaf 239) (.pivot 21 (.leaf 189) (.leaf 33)))))) (.leaf 31)) (.leaf 377)))))) (.pivot 17 (.pivot 11 (.leaf 34) (.pivot 19 (.pivot 21 (.leaf 242) (.pivot 16 (.leaf 55) (.pivot 6 (.leaf 54) (.pivot 24 (.pivot 8 (.leaf 77) (.pivot 13 (.leaf 35) (.pivot 18 (.leaf 76) (.pivot 23 (.leaf 63) (.leaf 33))))) (.leaf 31))))) (.leaf 377))) (.pivot 19 (.pivot 16 (.pivot 13 (.leaf 39) (.pivot 8 (.leaf 169) (.pivot 23 (.leaf 60) (.pivot 18 (.leaf 59) (.leaf 53))))) (.pivot 21 (.pivot 8 (.leaf 241) (.pivot 18 (.leaf 44) (.pivot 13 (.leaf 43) (.pivot 23 (.leaf 72) (.leaf 53))))) (.pivot 11 (.pivot 18 (.leaf 384) (.pivot 24 (.pivot 8 (.leaf 282) (.pivot 13 (.leaf 133) (.pivot 23 (.leaf 62) (.leaf 53)))) (.leaf 31))) (.pivot 6 (.pivot 24 (.pivot 8 (.leaf 52) (.pivot 13 (.leaf 401) (.pivot 18 (.leaf 132) (.pivot 23 (.leaf 66) (.leaf 53))))) (.leaf 31)) (.leaf 12))))) (.leaf 377)))) (.leaf 29)) (.leaf 374)) [5, 1, 3, 2] [10, 12, 7, 0, 4] (by decide +kernel)
theorem forces_013218 : ColourForcesClause fixedClauses [5, 1, 3, 2] [12, 7, 0, 4] := by
  exact colour_tree_join 10 forces_013219 forces_013476
theorem forces_013581 : ColourForcesClause fixedClauses [1, 3, 2] [5, 12, 7, 0, 4] := by
  exact ColourTree.check_sound (.pivot 9 (.pivot 14 (.pivot 22 (.pivot 6 (.leaf 356) (.pivot 11 (.leaf 151) (.pivot 24 (.pivot 16 (.leaf 239) (.pivot 21 (.leaf 189) (.pivot 19 (.pivot 17 (.pivot 8 (.leaf 77) (.pivot 13 (.leaf 35) (.pivot 18 (.leaf 76) (.pivot 23 (.leaf 63) (.leaf 33))))) (.pivot 8 (.leaf 79) (.pivot 13 (.leaf 80) (.pivot 18 (.leaf 78) (.pivot 23 (.leaf 67) (.leaf 33)))))) (.leaf 100)))) (.leaf 94)))) (.pivot 17 (.pivot 11 (.leaf 34) (.pivot 6 (.leaf 54) (.pivot 24 (.pivot 19 (.pivot 21 (.leaf 242) (.pivot 16 (.leaf 55) (.pivot 8 (.leaf 77) (.pivot 13 (.leaf 35) (.pivot 18 (.leaf 76) (.pivot 23 (.leaf 63) (.leaf 33))))))) (.leaf 100)) (.leaf 94)))) (.pivot 19 (.pivot 24 (.pivot 21 (.pivot 8 (.leaf 241) (.pivot 18 (.leaf 44) (.pivot 13 (.leaf 43) (.pivot 23 (.leaf 72) (.leaf 53))))) (.pivot 16 (.pivot 13 (.leaf 39) (.pivot 8 (.leaf 169) (.pivot 18 (.leaf 59) (.pivot 23 (.leaf 60) (.leaf 53))))) (.pivot 6 (.pivot 11 (.pivot 8 (.leaf 52) (.pivot 13 (.leaf 133) (.pivot 18 (.leaf 132) (.pivot 23 (.leaf 62) (.leaf 53))))) (.pivot 8 (.leaf 52) (.pivot 13 (.leaf 401) (.pivot 18 (.leaf 132) (.pivot 23 (.leaf 66) (.leaf 53)))))) (.pivot 11 (.pivot 8 (.leaf 282) (.pivot 13 (.leaf 133) (.pivot 18 (.leaf 384) (.pivot 23 (.leaf 62) (.leaf 53))))) (.leaf 12))))) (.leaf 386)) (.leaf 100)))) (.leaf 385)) (.leaf 6)) [1, 3, 2] [5, 12, 7, 0, 4] (by decide +kernel)
theorem forces_013217 : ColourForcesClause fixedClauses [1, 3, 2] [12, 7, 0, 4] := by
  exact colour_tree_join 5 forces_013218 forces_013581
theorem forces_013135 : ColourForcesClause fixedClauses [1, 3, 2] [7, 0, 4] := by
  exact colour_tree_join 12 forces_013136 forces_013217

#print axioms forces_013325
#print axioms forces_013267
#print axioms forces_013219
#print axioms forces_013476
#print axioms forces_013218
#print axioms forces_013581
#print axioms forces_013217
#print axioms forces_013135
end FiniteTopology.R865TenTargetReplay.SplitMixed009_080
