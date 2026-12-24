module

public import FiniteTopologyR865TenSplitMixed009_080TreeData
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow048

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_080
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_014745 : ColourForcesClause fixedClauses [19, 14, 9, 3, 2] [24, 12, 7, 0, 1, 4] := by
  exact ColourTree.check_sound (.pivot 5 (.pivot 10 (.pivot 15 (.pivot 20 (.pivot 22 (.pivot 18 (.leaf 78) (.pivot 8 (.leaf 79) (.pivot 13 (.leaf 80) (.pivot 6 (.pivot 16 (.pivot 23 (.leaf 67) (.pivot 11 (.pivot 21 (.leaf 8) (.leaf 156)) (.leaf 135))) (.leaf 311)) (.leaf 309))))) (.pivot 17 (.pivot 13 (.leaf 35) (.pivot 23 (.leaf 63) (.pivot 8 (.leaf 77) (.pivot 6 (.pivot 16 (.pivot 11 (.pivot 21 (.leaf 8) (.leaf 156)) (.leaf 135)) (.leaf 311)) (.leaf 309))))) (.pivot 6 (.pivot 16 (.pivot 11 (.pivot 21 (.leaf 8) (.leaf 156)) (.leaf 135)) (.leaf 359)) (.leaf 358)))) (.leaf 32)) (.leaf 361)) (.leaf 31)) (.leaf 386)) [19, 14, 9, 3, 2] [24, 12, 7, 0, 1, 4] (by decide +kernel)
theorem forces_014597 : ColourForcesClause fixedClauses [19, 14, 9, 3, 2] [12, 7, 0, 1, 4] := by
  exact colour_tree_join 24 forces_014598 forces_014745
theorem forces_014796 : ColourForcesClause fixedClauses [14, 9, 3, 2] [19, 12, 7, 0, 1, 4] := by
  exact ColourTree.check_sound (.pivot 10 (.pivot 5 (.pivot 20 (.pivot 15 (.pivot 22 (.pivot 18 (.leaf 78) (.pivot 8 (.leaf 79) (.pivot 13 (.leaf 80) (.pivot 24 (.pivot 11 (.pivot 21 (.pivot 23 (.leaf 67) (.pivot 6 (.pivot 16 (.leaf 8) (.leaf 158)) (.leaf 134))) (.leaf 270)) (.leaf 301)) (.pivot 6 (.pivot 11 (.pivot 16 (.pivot 21 (.leaf 8) (.leaf 156)) (.leaf 158)) (.leaf 135)) (.leaf 134)))))) (.pivot 17 (.pivot 13 (.leaf 35) (.pivot 8 (.leaf 77) (.pivot 24 (.pivot 11 (.pivot 23 (.leaf 63) (.pivot 21 (.pivot 6 (.pivot 16 (.leaf 8) (.leaf 158)) (.leaf 134)) (.leaf 270))) (.leaf 301)) (.pivot 6 (.pivot 11 (.pivot 16 (.pivot 21 (.leaf 8) (.leaf 156)) (.leaf 158)) (.leaf 135)) (.leaf 134))))) (.pivot 24 (.pivot 11 (.pivot 21 (.pivot 6 (.pivot 16 (.leaf 8) (.leaf 158)) (.leaf 134)) (.leaf 270)) (.leaf 360)) (.pivot 6 (.pivot 11 (.pivot 16 (.pivot 21 (.leaf 8) (.leaf 156)) (.leaf 158)) (.leaf 135)) (.leaf 134))))) (.leaf 27)) (.leaf 267)) (.leaf 100)) (.leaf 377)) [14, 9, 3, 2] [19, 12, 7, 0, 1, 4] (by decide +kernel)
theorem forces_014596 : ColourForcesClause fixedClauses [14, 9, 3, 2] [12, 7, 0, 1, 4] := by
  exact colour_tree_join 19 forces_014597 forces_014796
theorem forces_014482 : ColourForcesClause fixedClauses [14, 9, 3, 2] [7, 0, 1, 4] := by
  exact colour_tree_join 12 forces_014483 forces_014596
theorem forces_014368 : ColourForcesClause fixedClauses [14, 9, 3, 2] [0, 1, 4] := by
  exact colour_tree_join 7 forces_014369 forces_014482
theorem forces_014877 : ColourForcesClause fixedClauses [9, 3, 2] [14, 0, 1, 4] := by
  exact ColourTree.check_sound (.pivot 10 (.pivot 5 (.pivot 20 (.pivot 12 (.pivot 13 (.leaf 37) (.pivot 8 (.pivot 18 (.leaf 185) (.pivot 15 (.leaf 17) (.pivot 6 (.pivot 11 (.leaf 108) (.leaf 211)) (.leaf 21)))) (.pivot 15 (.pivot 18 (.leaf 185) (.pivot 23 (.leaf 65) (.pivot 6 (.pivot 11 (.pivot 16 (.pivot 21 (.leaf 8) (.leaf 159)) (.leaf 312)) (.leaf 211)) (.leaf 310)))) (.leaf 308)))) (.pivot 7 (.pivot 13 (.leaf 183) (.pivot 8 (.leaf 2) (.pivot 15 (.pivot 6 (.pivot 11 (.pivot 23 (.leaf 128) (.pivot 18 (.leaf 73) (.pivot 16 (.pivot 21 (.leaf 8) (.leaf 159)) (.leaf 312)))) (.leaf 211)) (.leaf 310)) (.leaf 308)))) (.pivot 15 (.pivot 6 (.pivot 11 (.pivot 22 (.pivot 18 (.leaf 142) (.pivot 8 (.leaf 141) (.pivot 16 (.pivot 21 (.leaf 8) (.leaf 159)) (.leaf 373)))) (.pivot 17 (.pivot 16 (.pivot 21 (.leaf 8) (.leaf 159)) (.leaf 373)) (.pivot 16 (.pivot 21 (.leaf 8) (.leaf 159)) (.leaf 373)))) (.leaf 211)) (.leaf 402)) (.leaf 264)))) (.leaf 30)) (.pivot 6 (.pivot 11 (.pivot 8 (.pivot 12 (.leaf 108) (.pivot 7 (.leaf 2) (.leaf 385))) (.pivot 13 (.pivot 7 (.leaf 127) (.pivot 12 (.leaf 37) (.leaf 385))) (.leaf 315))) (.leaf 211)) (.leaf 0))) (.leaf 29)) [9, 3, 2] [14, 0, 1, 4] (by decide +kernel)
theorem forces_014367 : ColourForcesClause fixedClauses [9, 3, 2] [0, 1, 4] := by
  exact colour_tree_join 14 forces_014368 forces_014877

#print axioms forces_014745
#print axioms forces_014597
#print axioms forces_014796
#print axioms forces_014596
#print axioms forces_014482
#print axioms forces_014368
#print axioms forces_014877
#print axioms forces_014367
end FiniteTopology.R865TenTargetReplay.SplitMixed009_080
