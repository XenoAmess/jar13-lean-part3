module

public import FiniteTopologyR865TenSplitMixed021_041TreeData
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow054
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow053
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow051

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed021_041
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_014827 : ColourForcesClause fixedClauses [10] [20, 15, 0, 5] := by
  exact colour_tree_join 7 forces_014828 forces_015145
theorem forces_014227 : ColourForcesClause fixedClauses [10] [15, 0, 5] := by
  exact colour_tree_join 20 forces_014228 forces_014827
theorem forces_013003 : ColourForcesClause fixedClauses [10] [0, 5] := by
  exact colour_tree_join 15 forces_013004 forces_014227
theorem forces_015218 : ColourForcesClause fixedClauses [18, 6, 4, 3, 2, 1, 20, 15] [10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 22 (.leaf 247) (.pivot 24 (.leaf 311) (.pivot 21 (.leaf 62) (.pivot 23 (.leaf 266) (.pivot 8 (.pivot 9 (.pivot 7 (.leaf 11) (.pivot 13 (.pivot 11 (.pivot 12 (.pivot 14 (.leaf 184) (.leaf 177)) (.leaf 84)) (.leaf 50)) (.leaf 234))) (.pivot 11 (.pivot 13 (.pivot 12 (.pivot 14 (.leaf 184) (.leaf 78)) (.leaf 141)) (.leaf 232)) (.leaf 233))) (.pivot 12 (.pivot 13 (.pivot 11 (.pivot 14 (.leaf 184) (.leaf 230)) (.leaf 2)) (.leaf 89)) (.leaf 231))))))) [18, 6, 4, 3, 2, 1, 20, 15] [10, 0, 5] (by decide +kernel)
theorem forces_015258 : ColourForcesClause fixedClauses [16, 6, 4, 3, 2, 1, 20, 15] [18, 10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 23 (.leaf 144) (.pivot 21 (.leaf 9) (.pivot 24 (.leaf 187) (.pivot 22 (.leaf 186) (.pivot 9 (.pivot 7 (.pivot 8 (.leaf 11) (.pivot 11 (.pivot 12 (.pivot 13 (.pivot 14 (.leaf 184) (.leaf 230)) (.leaf 89)) (.leaf 231)) (.leaf 2))) (.pivot 8 (.pivot 11 (.pivot 12 (.pivot 13 (.pivot 14 (.leaf 184) (.leaf 177)) (.leaf 234)) (.leaf 84)) (.leaf 50)) (.pivot 11 (.pivot 12 (.pivot 13 (.pivot 14 (.leaf 184) (.leaf 177)) (.leaf 89)) (.leaf 84)) (.leaf 2)))) (.pivot 11 (.pivot 12 (.pivot 13 (.pivot 14 (.leaf 184) (.leaf 78)) (.leaf 232)) (.leaf 141)) (.leaf 233))))))) [16, 6, 4, 3, 2, 1, 20, 15] [18, 10, 0, 5] (by decide +kernel)
theorem forces_015307 : ColourForcesClause fixedClauses [6, 4, 3, 2, 1, 20, 15] [16, 18, 10, 0, 5] := by
  exact ColourTree.check_sound (.pivot 17 (.pivot 23 (.leaf 269) (.pivot 7 (.pivot 21 (.leaf 263) (.pivot 8 (.pivot 9 (.leaf 11) (.pivot 22 (.leaf 248) (.pivot 24 (.leaf 270) (.pivot 11 (.pivot 12 (.pivot 13 (.pivot 14 (.leaf 184) (.leaf 78)) (.leaf 232)) (.leaf 141)) (.leaf 233))))) (.pivot 12 (.pivot 22 (.leaf 248) (.pivot 11 (.pivot 13 (.pivot 14 (.leaf 184) (.leaf 230)) (.leaf 89)) (.leaf 2))) (.leaf 143)))) (.pivot 21 (.leaf 263) (.pivot 13 (.pivot 12 (.pivot 11 (.pivot 14 (.leaf 184) (.leaf 177)) (.leaf 50)) (.leaf 84)) (.leaf 176))))) (.pivot 19 (.pivot 7 (.pivot 23 (.leaf 271) (.pivot 21 (.leaf 63) (.pivot 8 (.pivot 9 (.leaf 11) (.pivot 22 (.leaf 246) (.pivot 11 (.pivot 13 (.pivot 12 (.pivot 14 (.leaf 184) (.leaf 78)) (.leaf 141)) (.leaf 161)) (.leaf 51)))) (.pivot 12 (.pivot 14 (.pivot 11 (.pivot 13 (.leaf 184) (.leaf 89)) (.leaf 2)) (.leaf 153)) (.leaf 143))))) (.pivot 12 (.pivot 11 (.pivot 13 (.pivot 14 (.leaf 184) (.leaf 177)) (.leaf 176)) (.leaf 50)) (.leaf 84))) (.pivot 8 (.pivot 9 (.pivot 7 (.leaf 11) (.pivot 13 (.pivot 11 (.pivot 12 (.pivot 14 (.leaf 184) (.leaf 177)) (.leaf 84)) (.leaf 50)) (.leaf 176))) (.pivot 11 (.pivot 13 (.pivot 12 (.pivot 14 (.leaf 184) (.leaf 78)) (.leaf 141)) (.leaf 161)) (.leaf 51))) (.pivot 12 (.pivot 13 (.pivot 11 (.pivot 14 (.leaf 184) (.leaf 153)) (.leaf 2)) (.leaf 89)) (.leaf 143))))) [6, 4, 3, 2, 1, 20, 15] [16, 18, 10, 0, 5] (by decide +kernel)
theorem forces_015257 : ColourForcesClause fixedClauses [6, 4, 3, 2, 1, 20, 15] [18, 10, 0, 5] := by
  exact colour_tree_join 16 forces_015258 forces_015307
theorem forces_015217 : ColourForcesClause fixedClauses [6, 4, 3, 2, 1, 20, 15] [10, 0, 5] := by
  exact colour_tree_join 18 forces_015218 forces_015257

#print axioms forces_014827
#print axioms forces_014227
#print axioms forces_013003
#print axioms forces_015218
#print axioms forces_015258
#print axioms forces_015307
#print axioms forces_015257
#print axioms forces_015217
end FiniteTopology.R865TenTargetReplay.SplitMixed021_041
