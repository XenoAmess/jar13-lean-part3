module

public import FiniteTopologyR865TenSplitMixed009_080TreeData
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow049
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow048
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow046

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_080
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_014974 : ColourForcesClause fixedClauses [3, 2] [9, 0, 1, 4] := by
  exact ColourTree.check_sound (.pivot 5 (.pivot 10 (.pivot 20 (.pivot 15 (.pivot 12 (.pivot 18 (.leaf 185) (.pivot 8 (.leaf 17) (.pivot 13 (.leaf 37) (.pivot 6 (.pivot 11 (.pivot 23 (.leaf 65) (.pivot 16 (.pivot 21 (.leaf 8) (.leaf 237)) (.leaf 9))) (.leaf 322)) (.leaf 7))))) (.pivot 7 (.pivot 13 (.leaf 183) (.pivot 8 (.leaf 2) (.pivot 6 (.pivot 11 (.pivot 23 (.leaf 128) (.pivot 18 (.leaf 73) (.pivot 16 (.pivot 21 (.leaf 8) (.leaf 237)) (.leaf 9)))) (.leaf 322)) (.leaf 7)))) (.pivot 11 (.pivot 6 (.pivot 22 (.pivot 18 (.leaf 142) (.pivot 21 (.pivot 16 (.leaf 8) (.leaf 9)) (.leaf 370))) (.pivot 21 (.pivot 16 (.leaf 8) (.leaf 9)) (.leaf 370))) (.leaf 7)) (.leaf 371)))) (.leaf 140)) (.pivot 15 (.pivot 6 (.pivot 11 (.pivot 7 (.pivot 13 (.leaf 127) (.pivot 8 (.leaf 2) (.leaf 321))) (.pivot 12 (.pivot 8 (.leaf 17) (.pivot 13 (.leaf 37) (.leaf 321))) (.leaf 375))) (.leaf 48)) (.leaf 7)) (.leaf 140))) (.pivot 6 (.pivot 11 (.pivot 7 (.pivot 8 (.leaf 2) (.pivot 13 (.leaf 127) (.leaf 392))) (.pivot 12 (.pivot 8 (.leaf 108) (.pivot 13 (.leaf 37) (.leaf 392))) (.leaf 374))) (.leaf 47)) (.leaf 7))) (.leaf 6)) [3, 2] [9, 0, 1, 4] (by decide +kernel)
theorem forces_014366 : ColourForcesClause fixedClauses [3, 2] [0, 1, 4] := by
  exact colour_tree_join 9 forces_014367 forces_014974
theorem forces_013694 : ColourForcesClause fixedClauses [3, 2] [1, 4] := by
  exact colour_tree_join 0 forces_013695 forces_014366
theorem forces_012228 : ColourForcesClause fixedClauses [3, 2] [4] := by
  exact colour_tree_join 1 forces_012229 forces_013694
theorem forces_015072 : ColourForcesClause fixedClauses [11, 0, 1, 2] [3, 4] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 10 (.leaf 47) (.pivot 5 (.leaf 5) (.pivot 20 (.leaf 48) (.pivot 15 (.leaf 68) (.pivot 13 (.pivot 8 (.leaf 283) (.pivot 14 (.pivot 9 (.leaf 382) (.leaf 4)) (.leaf 334))) (.pivot 14 (.pivot 9 (.leaf 382) (.leaf 105)) (.leaf 194))))))) (.pivot 12 (.leaf 103) (.pivot 8 (.pivot 13 (.pivot 17 (.leaf 290) (.pivot 22 (.leaf 151) (.pivot 5 (.leaf 298) (.pivot 10 (.leaf 47) (.pivot 15 (.leaf 289) (.pivot 20 (.leaf 48) (.leaf 10))))))) (.pivot 9 (.pivot 14 (.pivot 17 (.leaf 34) (.pivot 22 (.leaf 151) (.pivot 5 (.leaf 254) (.pivot 20 (.leaf 48) (.pivot 19 (.pivot 10 (.leaf 47) (.pivot 15 (.leaf 253) (.leaf 10))) (.leaf 172)))))) (.leaf 194)) (.leaf 89))) (.pivot 14 (.pivot 9 (.pivot 17 (.leaf 34) (.pivot 22 (.leaf 151) (.pivot 5 (.leaf 254) (.pivot 20 (.leaf 48) (.pivot 24 (.pivot 19 (.pivot 10 (.leaf 47) (.pivot 15 (.leaf 253) (.leaf 10))) (.leaf 118)) (.leaf 174)))))) (.leaf 4)) (.leaf 341))))) [11, 0, 1, 2] [3, 4] (by decide +kernel)
theorem forces_015152 : ColourForcesClause fixedClauses [6, 0, 1, 2] [11, 3, 4] := by
  exact ColourTree.check_sound (.pivot 5 (.leaf 0) (.pivot 10 (.pivot 12 (.leaf 16) (.pivot 7 (.leaf 1) (.pivot 8 (.pivot 13 (.leaf 399) (.pivot 14 (.pivot 9 (.leaf 338) (.leaf 89)) (.leaf 194))) (.pivot 14 (.pivot 9 (.leaf 338) (.leaf 4)) (.leaf 341))))) (.pivot 15 (.leaf 21) (.pivot 14 (.pivot 9 (.pivot 20 (.leaf 256) (.pivot 24 (.pivot 19 (.pivot 12 (.leaf 357) (.pivot 22 (.leaf 356) (.pivot 7 (.leaf 1) (.pivot 17 (.leaf 54) (.leaf 10))))) (.pivot 13 (.pivot 12 (.leaf 357) (.pivot 7 (.leaf 1) (.pivot 22 (.leaf 356) (.pivot 17 (.leaf 54) (.leaf 10))))) (.leaf 168))) (.pivot 8 (.pivot 13 (.pivot 12 (.leaf 291) (.pivot 22 (.leaf 278) (.pivot 7 (.leaf 1) (.pivot 18 (.pivot 17 (.leaf 54) (.leaf 10)) (.leaf 162))))) (.leaf 123)) (.leaf 170)))) (.pivot 8 (.pivot 13 (.pivot 20 (.leaf 297) (.pivot 23 (.pivot 18 (.pivot 7 (.leaf 1) (.pivot 12 (.leaf 291) (.pivot 17 (.leaf 54) (.pivot 22 (.leaf 278) (.leaf 10))))) (.leaf 88)) (.leaf 153))) (.leaf 105)) (.leaf 4))) (.pivot 8 (.pivot 13 (.pivot 20 (.leaf 297) (.pivot 18 (.pivot 23 (.pivot 7 (.leaf 1) (.pivot 12 (.leaf 291) (.pivot 17 (.leaf 54) (.pivot 22 (.leaf 278) (.leaf 10))))) (.leaf 320)) (.leaf 163))) (.leaf 194)) (.leaf 334)))))) [6, 0, 1, 2] [11, 3, 4] (by decide +kernel)
theorem forces_015256 : ColourForcesClause fixedClauses [16, 13, 8, 0, 1, 2] [6, 11, 3, 4] := by
  exact ColourTree.check_sound (.pivot 5 (.leaf 232) (.pivot 10 (.leaf 394) (.pivot 20 (.leaf 277) (.pivot 15 (.leaf 46) (.pivot 18 (.pivot 23 (.pivot 21 (.pivot 7 (.leaf 57) (.pivot 12 (.leaf 188) (.pivot 17 (.leaf 55) (.pivot 22 (.leaf 189) (.leaf 10))))) (.pivot 12 (.leaf 285) (.pivot 22 (.leaf 233) (.pivot 7 (.leaf 57) (.pivot 17 (.leaf 55) (.leaf 10)))))) (.pivot 9 (.pivot 19 (.pivot 14 (.pivot 21 (.pivot 7 (.leaf 57) (.pivot 12 (.leaf 58) (.pivot 17 (.leaf 55) (.pivot 22 (.leaf 189) (.leaf 10))))) (.pivot 12 (.leaf 58) (.pivot 22 (.leaf 233) (.pivot 7 (.leaf 57) (.pivot 17 (.leaf 55) (.leaf 10)))))) (.leaf 320)) (.leaf 124)) (.leaf 153))) (.pivot 14 (.pivot 9 (.pivot 24 (.pivot 21 (.pivot 7 (.leaf 57) (.pivot 12 (.leaf 58) (.pivot 17 (.leaf 55) (.pivot 22 (.leaf 189) (.leaf 10))))) (.pivot 19 (.pivot 12 (.leaf 58) (.pivot 22 (.leaf 233) (.pivot 7 (.leaf 57) (.pivot 17 (.leaf 55) (.leaf 10))))) (.leaf 120))) (.leaf 121)) (.leaf 88)) (.leaf 163))))))) [16, 13, 8, 0, 1, 2] [6, 11, 3, 4] (by decide +kernel)
theorem forces_015338 : ColourForcesClause fixedClauses [21, 13, 8, 0, 1, 2] [16, 6, 11, 3, 4] := by
  exact ColourTree.check_sound (.pivot 5 (.leaf 296) (.pivot 10 (.leaf 49) (.pivot 18 (.pivot 15 (.leaf 276) (.pivot 23 (.pivot 20 (.leaf 51) (.pivot 7 (.leaf 235) (.pivot 17 (.leaf 234) (.pivot 12 (.leaf 188) (.pivot 22 (.leaf 189) (.leaf 10)))))) (.pivot 20 (.leaf 51) (.pivot 19 (.pivot 9 (.pivot 14 (.pivot 7 (.leaf 235) (.pivot 17 (.leaf 234) (.pivot 12 (.leaf 188) (.pivot 22 (.leaf 189) (.leaf 10))))) (.leaf 320)) (.leaf 153)) (.leaf 124))))) (.pivot 14 (.pivot 9 (.pivot 15 (.leaf 255) (.pivot 20 (.leaf 51) (.pivot 24 (.pivot 19 (.pivot 7 (.leaf 235) (.pivot 17 (.leaf 234) (.pivot 12 (.leaf 188) (.pivot 22 (.leaf 189) (.leaf 10))))) (.leaf 120)) (.leaf 121)))) (.leaf 88)) (.leaf 163))))) [21, 13, 8, 0, 1, 2] [16, 6, 11, 3, 4] (by decide +kernel)

#print axioms forces_014974
#print axioms forces_014366
#print axioms forces_013694
#print axioms forces_012228
#print axioms forces_015072
#print axioms forces_015152
#print axioms forces_015256
#print axioms forces_015338
end FiniteTopology.R865TenTargetReplay.SplitMixed009_080
