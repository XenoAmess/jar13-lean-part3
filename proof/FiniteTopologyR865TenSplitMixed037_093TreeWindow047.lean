module

public import FiniteTopologyR865TenSplitMixed037_093TreeData
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow046

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed037_093
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_012195 : ColourForcesClause fixedClauses [7, 8, 18, 5, 0] [12, 6, 17, 11] := by
  exact colour_tree_join 9 forces_012196 forces_012281
theorem forces_012332 : ColourForcesClause fixedClauses [8, 18, 5, 0] [7, 12, 6, 17, 11] := by
  exact ColourTree.check_sound (.pivot 9 (.pivot 10 (.pivot 2 (.leaf 24) (.pivot 21 (.pivot 3 (.leaf 16) (.pivot 1 (.leaf 14) (.pivot 20 (.pivot 22 (.pivot 4 (.leaf 25) (.pivot 19 (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 56) (.leaf 263)) (.leaf 9)) (.leaf 244)) (.leaf 3)) (.leaf 314))) (.leaf 272)) (.leaf 262)))) (.leaf 271))) (.pivot 20 (.pivot 2 (.leaf 24) (.pivot 21 (.pivot 22 (.pivot 3 (.leaf 16) (.pivot 19 (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 56) (.leaf 232)) (.leaf 9)) (.leaf 243)) (.leaf 3)) (.leaf 314))) (.leaf 142)) (.leaf 271))) (.leaf 249))) (.pivot 10 (.pivot 21 (.pivot 19 (.pivot 20 (.pivot 3 (.leaf 17) (.pivot 2 (.leaf 24) (.pivot 22 (.pivot 1 (.leaf 14) (.pivot 16 (.pivot 13 (.pivot 14 (.pivot 15 (.leaf 56) (.leaf 9)) (.leaf 89)) (.leaf 3)) (.leaf 91))) (.leaf 272)))) (.leaf 262)) (.leaf 314)) (.leaf 239)) (.pivot 14 (.pivot 15 (.pivot 16 (.pivot 13 (.pivot 3 (.leaf 22) (.pivot 19 (.pivot 20 (.pivot 21 (.pivot 22 (.leaf 56) (.leaf 142)) (.leaf 239)) (.leaf 249)) (.leaf 314))) (.leaf 3)) (.leaf 232)) (.leaf 9)) (.leaf 243)))) [8, 18, 5, 0] [7, 12, 6, 17, 11] (by decide +kernel)
theorem forces_012194 : ColourForcesClause fixedClauses [8, 18, 5, 0] [12, 6, 17, 11] := by
  exact colour_tree_join 7 forces_012195 forces_012332
theorem forces_012424 : ColourForcesClause fixedClauses [7, 18, 5, 0] [8, 12, 6, 17, 11] := by
  exact ColourTree.check_sound (.pivot 9 (.pivot 10 (.pivot 1 (.leaf 0) (.pivot 2 (.leaf 160) (.pivot 16 (.pivot 15 (.pivot 4 (.leaf 150) (.pivot 13 (.pivot 3 (.leaf 16) (.pivot 14 (.pivot 19 (.pivot 20 (.pivot 21 (.pivot 22 (.leaf 56) (.leaf 361)) (.leaf 359)) (.leaf 204)) (.leaf 360)) (.leaf 90))) (.leaf 6))) (.leaf 376)) (.leaf 92)))) (.pivot 20 (.pivot 22 (.pivot 2 (.leaf 167) (.pivot 19 (.pivot 1 (.leaf 0) (.pivot 21 (.pivot 13 (.pivot 15 (.pivot 4 (.leaf 151) (.pivot 14 (.pivot 16 (.leaf 56) (.leaf 92)) (.leaf 90))) (.leaf 153)) (.leaf 6)) (.leaf 353))) (.leaf 354))) (.leaf 142)) (.leaf 204))) (.pivot 19 (.pivot 10 (.pivot 1 (.leaf 0) (.pivot 20 (.pivot 21 (.pivot 22 (.pivot 15 (.pivot 4 (.leaf 150) (.pivot 16 (.pivot 13 (.pivot 14 (.leaf 56) (.leaf 89)) (.leaf 5)) (.leaf 92))) (.leaf 72)) (.leaf 361)) (.leaf 239)) (.leaf 204))) (.pivot 13 (.pivot 16 (.pivot 15 (.pivot 14 (.pivot 20 (.pivot 22 (.pivot 21 (.leaf 56) (.leaf 239)) (.leaf 142)) (.leaf 204)) (.leaf 90)) (.leaf 72)) (.leaf 92)) (.leaf 5))) (.leaf 322))) [7, 18, 5, 0] [8, 12, 6, 17, 11] (by decide +kernel)
theorem forces_012511 : ColourForcesClause fixedClauses [18, 5, 0] [7, 8, 12, 6, 17, 11] := by
  exact ColourTree.check_sound (.pivot 16 (.pivot 13 (.pivot 15 (.pivot 14 (.pivot 9 (.pivot 2 (.leaf 165) (.pivot 10 (.pivot 1 (.leaf 161) (.pivot 19 (.pivot 20 (.pivot 21 (.pivot 22 (.leaf 56) (.leaf 272)) (.leaf 271)) (.leaf 204)) (.leaf 314))) (.pivot 19 (.pivot 20 (.pivot 22 (.pivot 21 (.leaf 56) (.leaf 271)) (.leaf 142)) (.leaf 204)) (.leaf 314)))) (.pivot 10 (.pivot 19 (.pivot 21 (.pivot 20 (.pivot 22 (.leaf 56) (.leaf 361)) (.leaf 204)) (.leaf 239)) (.leaf 314)) (.pivot 19 (.pivot 20 (.pivot 21 (.pivot 22 (.leaf 56) (.leaf 142)) (.leaf 239)) (.leaf 204)) (.leaf 314)))) (.leaf 90)) (.leaf 9)) (.leaf 3)) (.leaf 92)) [18, 5, 0] [7, 8, 12, 6, 17, 11] (by decide +kernel)
theorem forces_012423 : ColourForcesClause fixedClauses [18, 5, 0] [8, 12, 6, 17, 11] := by
  exact colour_tree_join 7 forces_012424 forces_012511
theorem forces_012193 : ColourForcesClause fixedClauses [18, 5, 0] [12, 6, 17, 11] := by
  exact colour_tree_join 8 forces_012194 forces_012423
theorem forces_012562 : ColourForcesClause fixedClauses [5, 0] [18, 12, 6, 17, 11] := by
  exact ColourTree.check_sound (.leaf 38) [5, 0] [18, 12, 6, 17, 11] (by decide +kernel)

#print axioms forces_012195
#print axioms forces_012332
#print axioms forces_012194
#print axioms forces_012424
#print axioms forces_012511
#print axioms forces_012423
#print axioms forces_012193
#print axioms forces_012562
end FiniteTopology.R865TenTargetReplay.SplitMixed037_093
