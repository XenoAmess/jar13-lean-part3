module

public import FiniteTopologyR865TenSplitMixed009_080TreeData
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow052

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_080
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_016186 : ColourForcesClause fixedClauses [5, 10, 1, 2] [15, 11, 6, 0, 3, 4] := by
  exact ColourTree.check_sound (.pivot 14 (.pivot 24 (.pivot 9 (.pivot 19 (.pivot 21 (.pivot 7 (.leaf 117) (.pivot 12 (.leaf 188) (.pivot 13 (.pivot 8 (.pivot 17 (.leaf 187) (.pivot 23 (.pivot 18 (.leaf 61) (.leaf 38)) (.leaf 271))) (.leaf 28)) (.leaf 279)))) (.pivot 16 (.pivot 12 (.leaf 56) (.pivot 7 (.leaf 57) (.pivot 20 (.pivot 13 (.pivot 22 (.leaf 184) (.pivot 23 (.pivot 8 (.pivot 18 (.leaf 61) (.leaf 38)) (.leaf 28)) (.leaf 271))) (.leaf 279)) (.pivot 8 (.pivot 13 (.pivot 18 (.pivot 23 (.leaf 61) (.leaf 42)) (.leaf 38)) (.leaf 41)) (.leaf 28))))) (.pivot 20 (.pivot 13 (.pivot 23 (.pivot 8 (.pivot 18 (.leaf 61) (.leaf 38)) (.leaf 28)) (.leaf 271)) (.leaf 387)) (.pivot 8 (.pivot 13 (.pivot 18 (.pivot 23 (.leaf 61) (.leaf 42)) (.leaf 38)) (.leaf 41)) (.leaf 28))))) (.leaf 27)) (.leaf 140)) (.leaf 95)) (.leaf 376)) [5, 10, 1, 2] [15, 11, 6, 0, 3, 4] (by decide +kernel)
theorem forces_016006 : ColourForcesClause fixedClauses [5, 10, 1, 2] [11, 6, 0, 3, 4] := by
  exact colour_tree_join 15 forces_016007 forces_016186
theorem forces_015898 : ColourForcesClause fixedClauses [5, 10, 1, 2] [6, 0, 3, 4] := by
  exact colour_tree_join 11 forces_015899 forces_016006
theorem forces_015794 : ColourForcesClause fixedClauses [5, 10, 1, 2] [0, 3, 4] := by
  exact colour_tree_join 6 forces_015795 forces_015898
theorem forces_016255 : ColourForcesClause fixedClauses [10, 1, 2] [5, 0, 3, 4] := by
  exact ColourTree.check_sound (.pivot 13 (.pivot 8 (.pivot 6 (.pivot 12 (.leaf 291) (.pivot 7 (.leaf 1) (.pivot 23 (.pivot 18 (.pivot 22 (.leaf 278) (.pivot 17 (.leaf 54) (.pivot 9 (.pivot 14 (.pivot 19 (.pivot 24 (.leaf 61) (.leaf 386)) (.leaf 100)) (.leaf 385)) (.leaf 6)))) (.leaf 85)) (.leaf 287)))) (.pivot 11 (.pivot 7 (.leaf 283) (.pivot 12 (.leaf 103) (.pivot 23 (.pivot 18 (.pivot 9 (.pivot 14 (.pivot 17 (.leaf 34) (.pivot 19 (.pivot 24 (.leaf 61) (.leaf 386)) (.leaf 100))) (.leaf 385)) (.leaf 6)) (.leaf 85)) (.leaf 287)))) (.pivot 23 (.pivot 18 (.pivot 14 (.pivot 9 (.pivot 16 (.pivot 12 (.leaf 58) (.pivot 24 (.pivot 19 (.leaf 61) (.leaf 100)) (.leaf 94))) (.pivot 21 (.pivot 24 (.pivot 19 (.leaf 61) (.leaf 100)) (.leaf 94)) (.pivot 24 (.pivot 19 (.leaf 61) (.leaf 100)) (.leaf 94)))) (.leaf 6)) (.leaf 400)) (.leaf 85)) (.leaf 112)))) (.leaf 3)) (.pivot 14 (.pivot 9 (.pivot 6 (.pivot 12 (.leaf 357) (.pivot 7 (.leaf 1) (.leaf 403))) (.pivot 11 (.pivot 20 (.pivot 7 (.leaf 382) (.pivot 12 (.leaf 103) (.leaf 403))) (.leaf 41)) (.leaf 111))) (.leaf 6)) (.leaf 194))) [10, 1, 2] [5, 0, 3, 4] (by decide +kernel)
theorem forces_015793 : ColourForcesClause fixedClauses [10, 1, 2] [0, 3, 4] := by
  exact colour_tree_join 5 forces_015794 forces_016255
theorem forces_016346 : ColourForcesClause fixedClauses [1, 2] [10, 0, 3, 4] := by
  exact ColourTree.check_sound (.pivot 8 (.pivot 13 (.pivot 7 (.pivot 11 (.leaf 283) (.pivot 6 (.leaf 1) (.pivot 18 (.pivot 23 (.pivot 14 (.pivot 9 (.pivot 21 (.leaf 235) (.pivot 16 (.leaf 57) (.pivot 19 (.pivot 24 (.leaf 61) (.leaf 31)) (.leaf 101)))) (.leaf 191)) (.leaf 29)) (.leaf 40)) (.leaf 114)))) (.pivot 12 (.pivot 6 (.leaf 291) (.pivot 11 (.leaf 103) (.pivot 18 (.pivot 23 (.pivot 9 (.pivot 14 (.pivot 16 (.leaf 58) (.pivot 19 (.pivot 24 (.leaf 61) (.leaf 31)) (.leaf 101))) (.leaf 29)) (.leaf 191)) (.leaf 40)) (.leaf 114)))) (.pivot 18 (.pivot 23 (.pivot 9 (.pivot 14 (.pivot 19 (.pivot 24 (.leaf 61) (.leaf 31)) (.leaf 377)) (.leaf 29)) (.leaf 374)) (.leaf 40)) (.leaf 349)))) (.leaf 86)) (.pivot 14 (.pivot 9 (.pivot 11 (.pivot 7 (.leaf 382) (.pivot 12 (.leaf 103) (.leaf 345))) (.pivot 6 (.pivot 24 (.pivot 19 (.pivot 12 (.leaf 357) (.pivot 7 (.leaf 1) (.leaf 345))) (.leaf 118)) (.leaf 31)) (.leaf 113))) (.leaf 4)) (.leaf 29))) [1, 2] [10, 0, 3, 4] (by decide +kernel)
theorem forces_015792 : ColourForcesClause fixedClauses [1, 2] [0, 3, 4] := by
  exact colour_tree_join 10 forces_015793 forces_016346

#print axioms forces_016186
#print axioms forces_016006
#print axioms forces_015898
#print axioms forces_015794
#print axioms forces_016255
#print axioms forces_015793
#print axioms forces_016346
#print axioms forces_015792
end FiniteTopology.R865TenTargetReplay.SplitMixed009_080
