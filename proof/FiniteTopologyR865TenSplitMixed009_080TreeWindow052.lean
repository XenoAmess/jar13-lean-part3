module

public import FiniteTopologyR865TenSplitMixed009_080TreeData
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow051
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow050

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_080
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_015253 : ColourForcesClause fixedClauses [0, 1, 2] [6, 11, 3, 4] := by
  exact colour_tree_join 8 forces_015254 forces_015681
theorem forces_015151 : ColourForcesClause fixedClauses [0, 1, 2] [11, 3, 4] := by
  exact colour_tree_join 6 forces_015152 forces_015253
theorem forces_015071 : ColourForcesClause fixedClauses [0, 1, 2] [3, 4] := by
  exact colour_tree_join 11 forces_015072 forces_015151
theorem forces_015795 : ColourForcesClause fixedClauses [6, 5, 10, 1, 2] [0, 3, 4] := by
  exact ColourTree.check_sound (.pivot 12 (.leaf 323) (.pivot 7 (.leaf 1) (.pivot 15 (.pivot 20 (.pivot 22 (.leaf 22) (.pivot 17 (.leaf 54) (.pivot 9 (.pivot 14 (.pivot 24 (.pivot 19 (.leaf 82) (.pivot 8 (.pivot 13 (.pivot 18 (.pivot 23 (.leaf 110) (.leaf 366)) (.leaf 120)) (.leaf 367)) (.leaf 118))) (.pivot 8 (.pivot 18 (.pivot 13 (.pivot 23 (.leaf 110) (.leaf 125)) (.leaf 123)) (.leaf 351)) (.leaf 347))) (.pivot 8 (.pivot 18 (.pivot 13 (.pivot 23 (.leaf 110) (.leaf 320)) (.leaf 194)) (.leaf 343)) (.leaf 341))) (.pivot 23 (.pivot 8 (.pivot 18 (.pivot 13 (.leaf 110) (.leaf 89)) (.leaf 88)) (.leaf 4)) (.leaf 90))))) (.pivot 8 (.pivot 22 (.leaf 22) (.pivot 9 (.pivot 14 (.pivot 17 (.leaf 54) (.pivot 24 (.pivot 19 (.pivot 13 (.pivot 18 (.pivot 23 (.leaf 61) (.leaf 42)) (.leaf 273)) (.leaf 41)) (.leaf 267)) (.leaf 32))) (.leaf 30)) (.leaf 375))) (.leaf 404))) (.pivot 14 (.pivot 9 (.pivot 24 (.pivot 22 (.leaf 148) (.pivot 19 (.pivot 17 (.leaf 54) (.pivot 20 (.pivot 8 (.pivot 13 (.pivot 18 (.pivot 23 (.leaf 61) (.leaf 272)) (.leaf 38)) (.leaf 279)) (.leaf 28)) (.pivot 8 (.pivot 13 (.pivot 18 (.pivot 23 (.leaf 61) (.leaf 42)) (.leaf 38)) (.leaf 41)) (.leaf 28)))) (.leaf 27))) (.leaf 361)) (.leaf 140)) (.leaf 264))))) [6, 5, 10, 1, 2] [0, 3, 4] (by decide +kernel)
theorem forces_015899 : ColourForcesClause fixedClauses [11, 5, 10, 1, 2] [6, 0, 3, 4] := by
  exact ColourTree.check_sound (.pivot 7 (.leaf 316) (.pivot 12 (.leaf 103) (.pivot 20 (.pivot 15 (.pivot 9 (.pivot 14 (.pivot 17 (.leaf 34) (.pivot 22 (.leaf 151) (.pivot 19 (.pivot 24 (.leaf 82) (.pivot 8 (.pivot 13 (.pivot 18 (.pivot 23 (.leaf 110) (.leaf 125)) (.leaf 351)) (.leaf 123)) (.leaf 347))) (.pivot 24 (.pivot 8 (.pivot 13 (.pivot 18 (.pivot 23 (.leaf 110) (.leaf 366)) (.leaf 120)) (.leaf 367)) (.leaf 118)) (.pivot 8 (.pivot 13 (.pivot 18 (.pivot 23 (.leaf 110) (.leaf 125)) (.leaf 120)) (.leaf 123)) (.leaf 118)))))) (.pivot 8 (.pivot 13 (.pivot 17 (.leaf 203) (.pivot 18 (.pivot 23 (.leaf 110) (.leaf 320)) (.leaf 343))) (.leaf 194)) (.leaf 341))) (.pivot 8 (.pivot 13 (.pivot 17 (.leaf 203) (.pivot 23 (.pivot 18 (.leaf 110) (.leaf 88)) (.leaf 90))) (.leaf 89)) (.leaf 4))) (.pivot 9 (.pivot 14 (.pivot 24 (.pivot 19 (.pivot 17 (.leaf 34) (.pivot 22 (.leaf 151) (.pivot 8 (.pivot 13 (.pivot 18 (.pivot 23 (.leaf 61) (.leaf 272)) (.leaf 38)) (.leaf 279)) (.leaf 28)))) (.leaf 27)) (.leaf 361)) (.leaf 264)) (.leaf 140))) (.pivot 9 (.pivot 14 (.pivot 24 (.pivot 19 (.pivot 17 (.leaf 34) (.pivot 22 (.leaf 151) (.pivot 18 (.pivot 8 (.pivot 13 (.pivot 23 (.leaf 61) (.leaf 42)) (.leaf 41)) (.leaf 404)) (.leaf 273)))) (.leaf 267)) (.leaf 32)) (.leaf 30)) (.leaf 375))))) [11, 5, 10, 1, 2] [6, 0, 3, 4] (by decide +kernel)
theorem forces_016008 : ColourForcesClause fixedClauses [20, 15, 5, 10, 1, 2] [11, 6, 0, 3, 4] := by
  exact ColourTree.check_sound (.pivot 16 (.pivot 9 (.pivot 14 (.pivot 12 (.leaf 56) (.pivot 7 (.leaf 57) (.pivot 19 (.pivot 24 (.leaf 82) (.pivot 22 (.leaf 184) (.pivot 8 (.pivot 17 (.leaf 55) (.pivot 18 (.pivot 13 (.pivot 23 (.leaf 110) (.leaf 125)) (.leaf 123)) (.leaf 121))) (.leaf 119)))) (.pivot 13 (.pivot 8 (.pivot 22 (.leaf 184) (.pivot 23 (.pivot 18 (.leaf 110) (.leaf 120)) (.leaf 124))) (.leaf 118)) (.leaf 122))))) (.pivot 8 (.pivot 13 (.pivot 12 (.leaf 56) (.pivot 18 (.pivot 23 (.leaf 110) (.leaf 320)) (.leaf 333))) (.leaf 194)) (.leaf 335))) (.pivot 13 (.pivot 8 (.pivot 23 (.pivot 18 (.leaf 110) (.leaf 88)) (.leaf 154)) (.leaf 4)) (.leaf 152))) (.pivot 8 (.pivot 18 (.pivot 13 (.pivot 23 (.leaf 110) (.pivot 21 (.pivot 7 (.leaf 117) (.pivot 9 (.pivot 17 (.leaf 187) (.pivot 19 (.pivot 14 (.pivot 24 (.leaf 82) (.leaf 125)) (.leaf 320)) (.leaf 124))) (.leaf 154))) (.pivot 9 (.pivot 19 (.pivot 14 (.pivot 24 (.leaf 82) (.leaf 125)) (.leaf 320)) (.leaf 124)) (.leaf 154)))) (.pivot 9 (.pivot 21 (.pivot 14 (.pivot 7 (.leaf 117) (.pivot 19 (.pivot 24 (.leaf 82) (.leaf 123)) (.leaf 122))) (.leaf 194)) (.pivot 19 (.pivot 14 (.pivot 24 (.leaf 82) (.leaf 123)) (.leaf 194)) (.leaf 122))) (.leaf 152))) (.pivot 14 (.pivot 24 (.pivot 9 (.pivot 21 (.pivot 19 (.leaf 82) (.leaf 120)) (.pivot 19 (.leaf 82) (.leaf 120))) (.leaf 88)) (.leaf 121)) (.leaf 333))) (.pivot 14 (.pivot 24 (.pivot 9 (.pivot 19 (.leaf 82) (.leaf 118)) (.leaf 4)) (.leaf 119)) (.leaf 335)))) [20, 15, 5, 10, 1, 2] [11, 6, 0, 3, 4] (by decide +kernel)
theorem forces_016131 : ColourForcesClause fixedClauses [15, 5, 10, 1, 2] [20, 11, 6, 0, 3, 4] := by
  exact ColourTree.check_sound (.pivot 8 (.pivot 13 (.pivot 21 (.pivot 7 (.leaf 117) (.pivot 12 (.leaf 188) (.pivot 18 (.pivot 23 (.pivot 17 (.leaf 187) (.pivot 19 (.pivot 22 (.leaf 189) (.pivot 9 (.pivot 14 (.pivot 24 (.leaf 61) (.leaf 32)) (.leaf 30)) (.leaf 375))) (.leaf 102))) (.leaf 42)) (.leaf 273)))) (.pivot 18 (.pivot 23 (.pivot 16 (.pivot 12 (.leaf 56) (.pivot 22 (.leaf 184) (.pivot 7 (.leaf 57) (.pivot 9 (.pivot 19 (.pivot 14 (.pivot 24 (.leaf 61) (.leaf 32)) (.leaf 30)) (.leaf 102)) (.leaf 319))))) (.pivot 9 (.pivot 19 (.pivot 14 (.pivot 24 (.leaf 61) (.leaf 32)) (.leaf 30)) (.leaf 102)) (.leaf 319))) (.leaf 42)) (.leaf 274))) (.leaf 41)) (.leaf 378)) [15, 5, 10, 1, 2] [20, 11, 6, 0, 3, 4] (by decide +kernel)
theorem forces_016007 : ColourForcesClause fixedClauses [15, 5, 10, 1, 2] [11, 6, 0, 3, 4] := by
  exact colour_tree_join 20 forces_016008 forces_016131

#print axioms forces_015253
#print axioms forces_015151
#print axioms forces_015071
#print axioms forces_015795
#print axioms forces_015899
#print axioms forces_016008
#print axioms forces_016131
#print axioms forces_016007
end FiniteTopology.R865TenTargetReplay.SplitMixed009_080
